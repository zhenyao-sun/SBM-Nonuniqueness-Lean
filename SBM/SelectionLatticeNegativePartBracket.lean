import SBM.SelectionLatticeContinuousCoordinate
import SBM.SelectionWalshGapComparison

namespace SBM.SelectionLatticeCoordinate

open MeasureTheory Set Filter
open SBM.SelectionLatticeDuhamel SBM.SelectionLatticeWalshCells SBM.SelectionLatticeMildKernel
open SBM.SelectionLatticeMild
open SBM.SelectionWalshFrozenGap SBM.SelectionWalshGapComparison

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The coordinate Walsh coefficient relative to unit-variance cell noise. -/
noncomputable def normalizeCellCoeff (h x : ℝ) : ℝ := (Real.sqrt h)⁻¹ * x

omit [IsProbabilityMeasure P] in
/-- The square compensator of the actual cell-local Walsh integrand is the
time integral of the square of its normalized coordinate coefficient. -/
theorem crossCell_localRow_sq {h T s t : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (ht : t ≤ T)
    (i : ℤ) (g : PredictableL2 F) (c : ℝ → Ω → ℝ)
    (hg : g.val =ᵐ[noiseProductMeasure P] fun z => localRow h T i z.2 * c z.2.1 z.1) :
    crossCell g g s t =ᵐ[P] fun ω => ∫ r in Ioc s t, (normalizeCellCoeff h (c r ω)) ^ 2 := by
  have htime : ∀ᵐ r ∂volume.restrict (Ioc s t), r ≠ T :=
    ae_restrict_le (ae_iff.mpr (by simp : volume {r : ℝ | ¬r ≠ T} = 0))
  have hμ : intensity.restrict (Ioc s t ×ˢ (univ : Set ℝ)) = (volume.restrict (Ioc s t)).prod volume := by
    rw [intensity_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc s t ⊆ Ioi (0 : ℝ) from fun _ hr => hs.trans_lt hr.1)]
  have hcellIndex : ∀ x, (cellIndex h x = i) ↔ x ∈ cell h i :=
    fun x => (mem_cell_iff_index hh i x).symm
  have hsep (ω : Ω) :
      (∫ z, (c z.1 ω) ^ 2 * (cell h i).indicator (fun _ => (h⁻¹) ^ 2) z.2
        ∂(volume.restrict (Ioc s t)).prod volume) =
      ∫ r in Ioc s t, (normalizeCellCoeff h (c r ω)) ^ 2 := by
    have hSpatial : (∫ y, (cell h i).indicator (fun _ => (h⁻¹) ^ 2) y) =
        ∫ _ in cell h i, (h⁻¹) ^ 2 :=
      integral_indicator (measurableSet_Ico : MeasurableSet (cell h i))
    rw [integral_prod_mul (fun r => (c r ω) ^ 2)
      ((cell h i).indicator (fun _ => (h⁻¹) ^ 2)), hSpatial, setIntegral_const,
      measureReal_def, volume_cell, ENNReal.toReal_ofReal hh.le]
    have hscale : h * (h⁻¹) ^ 2 = ((Real.sqrt h)⁻¹) ^ 2 := by
      rw [inv_pow, inv_pow, Real.sq_sqrt hh.le]
      field_simp
    simp only [smul_eq_mul, hscale, normalizeCellCoeff, mul_pow, integral_const_mul]
    exact mul_comm _ _
  filter_upwards [Measure.ae_ae_of_ae_prod hg] with ω hω
  unfold crossCell
  rw [hμ, ← hsep ω]
  apply integral_congr_ae
  have hω' := ae_restrict_le (s := Ioc s t ×ˢ (univ : Set ℝ)) hω
  rw [hμ] at hω'
  have hr : ∀ᵐ z ∂(volume.restrict (Ioc s t)).prod (volume : Measure ℝ),
      z.1 ∈ Ioc s t ∧ z.1 ≠ T :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).and htime)
  filter_upwards [hω', hr] with z hz hzt
  have hz' : 0 < z.1 ∧ z.1 < T :=
    ⟨hs.trans_lt hzt.1.1, lt_of_le_of_ne (hzt.1.2.trans ht) hzt.2⟩
  rw [hz, localRow_eq_indicator, if_pos hz']
  by_cases hx : z.2 ∈ cell h i
  · rw [if_pos ((hcellIndex _).mpr hx), indicator_of_mem hx]
    ring
  · rw [if_neg (fun H => hx ((hcellIndex _).mp H)), indicator_of_notMem hx]
    ring

/-- Exact conditional square compensation with the normalized scalar
diagonal noise rate used by the negative-part test. -/
theorem condExp_localRow_square_zero (W : WhiteNoise F) {h T s t : ℝ}
    (hh : 0 < h) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (i : ℤ) (g : PredictableL2 F) (c : ℝ → Ω → ℝ)
    (hg : g.val =ᵐ[noiseProductMeasure P] fun z => localRow h T i z.2 * c z.2.1 z.1) :
    P[(fun ω => walshIncrement W g s t ω ^ 2 -
      ∫ r in Ioc s t, (normalizeCellCoeff h (c r ω)) ^ 2) | F.filtration s] =ᵐ[P] 0 := by
  have H := condExp_walsh_crossCell_zero W g g hs hst
  refine (condExp_congr_ae ?_).trans H
  filter_upwards [crossCell_localRow_sq hh hs ht i g c hg] with ω hω
  simp only [hω, pow_two]

/-- The true normalized coefficient of a same-noise regularized gap is
Lipschitz in the gap at that site, with its exact spatial normalization. -/
theorem abs_normalize_regularized_gap_le {h η : ℝ} (hη : 0 < η) (x y : ℝ) :
    |normalizeCellCoeff h (regularizedCoeff η x - regularizedCoeff η y)| ≤
      ((Real.sqrt h)⁻¹ * (2 * Real.sqrt η)⁻¹) * |x - y| := by
  have hs : 0 ≤ (Real.sqrt h)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [normalizeCellCoeff, abs_mul, abs_of_nonneg hs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hs
  simpa only [div_eq_mul_inv, mul_comm] using abs_regularizedCoeff_sub_le hη x y

/-- Difference of two local predictable integrands in the same white noise. -/
def subtractWalshInputs (g k : PredictableL2 F) : PredictableL2 F where
  val := g.val - k.val
  predictable := g.predictable.sub k.predictable
  squareIntegrable := g.squareIntegrable.sub k.squareIntegrable

/-- The continuous gap's martingale term is a single same-noise Walsh
integral of the difference of the two predictable integrands. -/
theorem walshProcess_subtractWalshInputs (W : WhiteNoise F)
    (g k : PredictableL2 F) (t : ℝ) :
    W.walshProcess (subtractWalshInputs g k) t =ᵐ[P]
      fun ω => W.walshProcess g t ω - W.walshProcess k t ω := by
  have hlin := W.walshIntegral.linear 1 (-1) (g.restrictTime t) (k.restrictTime t)
    ((subtractWalshInputs g k).restrictTime t)
    (Eventually.of_forall fun z => by
      change (timeCut Ω t).indicator (g.val - k.val) z =
        1 * (timeCut Ω t).indicator g.val z + (-1) * (timeCut Ω t).indicator k.val z
      by_cases hz : z ∈ timeCut Ω t <;> simp [hz, sub_eq_add_neg])
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at hlin
  filter_upwards [W.walshProcess_ae_eq (subtractWalshInputs g k) t,
    W.walshProcess_ae_eq g t, W.walshProcess_ae_eq k t,
    Lp.coeFn_sub (W.walshIntegral.integral (g.restrictTime t))
      (W.walshIntegral.integral (k.restrictTime t))] with ω h₀ h₁ h₂ h₃
  rw [h₀, h₁, h₂, hlin, h₃, Pi.sub_apply]

/-- The martingale of the two regularized site versions has precisely the
normalized diagonal square compensator, even when the versions only agree
with the original predictable fields at each fixed time almost surely. -/
theorem condExp_regularized_site_gap_square_zero (W : WhiteNoise F)
    {h η T s t : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (i : ℤ) (f₁ f₂ : ℤ → ℝ) (b₁ b₂ u₁ u₂ : Field Ω)
    (hu₁ : IsLatticeMild W h (regularizedCoeff η) f₁ b₁ u₁)
    (hu₂ : IsLatticeMild W h (regularizedCoeff η) f₂ b₂ u₂)
    (Y₁ Y₂ : ℝ → Ω → ℝ)
    (hYm₁ : Measurable (Function.uncurry Y₁)) (hYm₂ : Measurable (Function.uncurry Y₂))
    (hY₁ : ∀ r ∈ Icc 0 T, Y₁ r =ᵐ[P] fun ω => u₁ ω r (site h i))
    (hY₂ : ∀ r ∈ Icc 0 T, Y₂ r =ᵐ[P] fun ω => u₂ ω r (site h i))
    (g k : PredictableL2 F)
    (hg : ∀ z, g.val z = localRow h T i z.2 * regularizedCoeff η (u₁ z.1 z.2.1 z.2.2))
    (hk : ∀ z, k.val z = localRow h T i z.2 * regularizedCoeff η (u₂ z.1 z.2.1 z.2.2)) :
    P[(fun ω => (walshIncrement W g s t ω - walshIncrement W k s t ω) ^ 2 -
      ∫ r in Ioc s t, (normalizeCellCoeff h (regularizedCoeff η (Y₁ r ω) -
        regularizedCoeff η (Y₂ r ω))) ^ 2) | F.filtration s] =ᵐ[P] 0 := by
  let c r ω := regularizedCoeff η (Y₁ r ω) - regularizedCoeff η (Y₂ r ω)
  have hc : (subtractWalshInputs g k).val =ᵐ[noiseProductMeasure P]
      fun z => localRow h T i z.2 * c z.2.1 z.1 := by
    filter_upwards [local_coefficient_ae_eq W hh f₁ b₁ u₁ hu₁ i Y₁ hYm₁ hY₁,
      local_coefficient_ae_eq W hh f₂ b₂ u₂ hu₂ i Y₂ hYm₂ hY₂] with z h₁ h₂
    change g.val z - k.val z = _
    rw [hg, hk, h₁, h₂]
    exact (mul_sub _ _ _).symm
  refine (condExp_congr_ae ?_).trans (condExp_localRow_square_zero W hh hs hst ht i _ c hc)
  filter_upwards [walshProcess_subtractWalshInputs W g k t,
    walshProcess_subtractWalshInputs W g k s] with ω h₁ h₂
  simp only [walshIncrement, h₁, h₂]
  ring

end SBM.SelectionLatticeCoordinate
