import SBM.SelectionLatticeNegativePartBracket
import SBM.SelectionLatticeNegativePartIntegrability

namespace SBM.SelectionLatticeCoordinate

open MeasureTheory Set Filter
open SBM.SelectionLatticeDuhamel SBM.SelectionLatticeMild SBM.SelectionLatticeWalshCells
open SBM.SelectionLatticeNegativePart

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

def coordinateGap (Y U : ℤ → ℝ → Ω → ℝ) (i : ℤ) (t : ℝ) (ω : Ω) :=
  Y i t ω - U i t ω

noncomputable def coordinateSourceGap (h : ℝ) (b c : Field Ω) (i : ℤ) (t : ℝ) (ω : Ω) :=
  cellSource h b ω t i - cellSource h c ω t i

noncomputable def coordinateNoiseGap (h η : ℝ) (Y U : ℤ → ℝ → Ω → ℝ)
    (i : ℤ) (t : ℝ) (ω : Ω) :=
  normalizeCellCoeff h (regularizedCoeff η (Y i t ω) - regularizedCoeff η (U i t ω))

omit [IsProbabilityMeasure P] in
private theorem cellSource_estimates {h : ℝ} (hh : 0 < h) (b c : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    {B C : ℝ} (hB : ∀ ω t x, |b ω t x| ≤ B) (hC : ∀ ω t x, |c ω t x| ≤ C)
    (horder : ∀ ω t x, c ω t x ≤ b ω t x) (i : ℤ) (t : ℝ) (ω : Ω) :
    0 ≤ coordinateSourceGap h b c i t ω ∧ |coordinateSourceGap h b c i t ω| ≤ B + C := by
  let μ := volume.restrict (cell h i)
  have hvol : μ univ = ENNReal.ofReal h := by rw [Measure.restrict_apply_univ, volume_cell]
  letI : IsFiniteMeasure μ := ⟨hvol ▸ ENNReal.ofReal_lt_top⟩
  have hE : Measurable (fun x : ℝ => (ω, t, x)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hmb : Measurable (b ω t) := (hb.mono F.predictable_le le_rfl).comp hE
  have hmc : Measurable (c ω t) := (hc.mono F.predictable_le le_rfl).comp hE
  have hiB : Integrable (b ω t) μ := (integrable_const B).mono' hmb.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB ω t x)
  have hiC : Integrable (c ω t) μ := (integrable_const C).mono' hmc.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC ω t x)
  have hpos : 0 ≤ coordinateSourceGap h b c i t ω := by
    apply sub_nonneg.mpr
    exact mul_le_mul_of_nonneg_left (integral_mono hiC hiB (horder ω t)) (inv_nonneg.mpr hh.le)
  refine ⟨hpos, ?_⟩
  rw [abs_of_nonneg hpos, coordinateSourceGap, cellSource, cellSource, ← mul_sub]
  have hBound := integral_mono (hiB.sub hiC) (integrable_const (B + C)) (fun x => by
    change b ω t x - c ω t x ≤ B + C
    linarith only [(le_abs_self (b ω t x)).trans (hB ω t x), (neg_le_abs (c ω t x)).trans (hC ω t x)])
  have hm : (∫ _ : ℝ, B + C ∂μ) = h * (B + C) := by
    rw [integral_const, measureReal_def, hvol, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
  rw [← integral_sub hiB hiC]
  exact (mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hh.le)).trans_eq
    (by rw [hm, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul])

private theorem gap_firstMoment {h T : ℝ} (hT : 0 ≤ T) (W : WhiteNoise F)
    {σ : ℝ → ℝ} (f g : ℤ → ℝ) (b c u v : Field Ω)
    (hu : IsLatticeMild W h σ f b u) (hv : IsLatticeMild W h σ g c v)
    (Y U : ℤ → ℝ → Ω → ℝ)
    (hY : ∀ i t, t ∈ Icc 0 T → Y i t =ᵐ[P] fun ω => u ω t (site h i))
    (hU : ∀ i t, t ∈ Icc 0 T → U i t =ᵐ[P] fun ω => v ω t (site h i)) :
    ∃ C, ∀ i t, t ∈ Icc 0 T →
      Integrable (coordinateGap Y U i t) P ∧ (∫ ω, |coordinateGap Y U i t ω| ∂P) ≤ C := by
  obtain ⟨A, hA⟩ := hu.2.2.2.1 T hT
  obtain ⟨B, hB⟩ := hv.2.2.2.1 T hT
  refine ⟨2 + A + B, fun i t ht => ?_⟩
  have hu₂ := hA t ht (site h i)
  have hv₂ := hB t ht (site h i)
  let G (ω : Ω) := (u ω t (site h i)) ^ 2 + (v ω t (site h i)) ^ 2 + 2
  have hG : Integrable G P := (hu₂.1.add hv₂.1).add (integrable_const _)
  have hb' : ∀ᵐ ω ∂P, |coordinateGap Y U i t ω| ≤ G ω := by
    filter_upwards [hY i t ht, hU i t ht] with ω hYω hUω
    simp only [coordinateGap, hYω, hUω]
    refine (abs_sub _ _).trans ?_
    dsimp only [G]
    nlinarith only [sq_nonneg (|u ω t (site h i)| - 1), sq_abs (u ω t (site h i)),
      sq_nonneg (|v ω t (site h i)| - 1), sq_abs (v ω t (site h i)),
      abs_nonneg (u ω t (site h i)), abs_nonneg (v ω t (site h i))]
  have hZ : AEStronglyMeasurable (coordinateGap Y U i t) P := by
    have Hu := (hu.1.comp (F.measurable_predictable_eval t (site h i) ht.1)).mono
      (F.filtration.le t) le_rfl
    have Hv := (hv.1.comp (F.measurable_predictable_eval t (site h i) ht.1)).mono
      (F.filtration.le t) le_rfl
    exact ((Hu.aestronglyMeasurable.congr (hY i t ht).symm).sub
      (Hv.aestronglyMeasurable.congr (hU i t ht).symm))
  have hI : Integrable (coordinateGap Y U i t) P :=
    hG.mono' hZ (by simpa only [Real.norm_eq_abs] using hb')
  refine ⟨hI, (integral_mono_ae hI.abs hG hb').trans ?_⟩
  have hInt : (∫ ω, G ω ∂P) =
      ((∫ ω, (u ω t (site h i)) ^ 2 ∂P) + ∫ ω, (v ω t (site h i)) ^ 2 ∂P) + 2 := by
    have H : (∫ ω, G ω ∂P) =
        ((∫ ω, (u ω t (site h i)) ^ 2 ∂P) + ∫ ω, (v ω t (site h i)) ^ 2 ∂P) + ∫ _ : Ω, 2 ∂P :=
      (integral_add (hu₂.1.add hv₂.1) (integrable_const _)).trans
        (congrArg (· + (∫ _ : Ω, 2 ∂P)) (integral_add hu₂.1 hv₂.1))
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using H
  rw [hInt]
  linarith only [hu₂.2, hv₂.2]

set_option maxHeartbeats 700000 in
/-- For the actual continuous versions of the regularized lattice fields,
the only remaining stochastic input to whole-lattice comparison is the
scalar expected smooth-test identity for their exact coordinate gap. -/
theorem ae_coordinate_order_of_expected_test (W : WhiteNoise F) {h η T : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hT : 0 ≤ T) (f g : ℤ → ℝ) (b c u v : Field Ω)
    (hu : IsLatticeMild W h (regularizedCoeff η) f b u)
    (hv : IsLatticeMild W h (regularizedCoeff η) g c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hf : ∀ i, g i ≤ f i) {B C : ℝ} (hB : ∀ ω t x, |b ω t x| ≤ B)
    (hC : ∀ ω t x, |c ω t x| ≤ C) (horder : ∀ ω t x, c ω t x ≤ b ω t x)
    (Y U : ℤ → ℝ → Ω → ℝ)
    (hYm : ∀ i, Measurable (Function.uncurry (Y i)))
    (hUm : ∀ i, Measurable (Function.uncurry (U i)))
    (hY : ∀ i t, t ∈ Icc 0 T → Y i t =ᵐ[P] fun ω => u ω t (site h i))
    (hU : ∀ i t, t ∈ Icc 0 T → U i t =ᵐ[P] fun ω => v ω t (site h i))
    (hYc : ∀ᵐ ω ∂P, ∀ i, ContinuousOn (fun t => Y i t ω) (Icc 0 T))
    (hUc : ∀ᵐ ω ∂P, ∀ i, ContinuousOn (fun t => U i t ω) (Icc 0 T))
    (hTest : ∀ ε > 0, ∀ i t, t ∈ Icc 0 T →
      (∫ ω, smoothNeg ε (coordinateGap Y U i t ω) ∂P) = smoothNeg ε (f i - g i) +
        ∫ s in Ioc 0 t, ∫ ω, smoothTestRate ε (2 * h ^ 2)⁻¹ (coordinateGap Y U)
          (coordinateSourceGap h b c) (coordinateNoiseGap h η Y U) i s ω ∂P) :
    ∀ᵐ ω ∂P, ∀ i t, t ∈ Icc 0 T → U i t ω ≤ Y i t ω := by
  let a := (2 * h ^ 2)⁻¹
  let L := (Real.sqrt h)⁻¹ * (2 * Real.sqrt η)⁻¹
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let d := coordinateGap Y U
  let q := coordinateSourceGap h b c
  let σ := coordinateNoiseGap h η Y U
  have hd (i : ℤ) : Measurable (Function.uncurry (d i)) := (hYm i).sub (hUm i)
  have hqm (i : ℤ) : Measurable (Function.uncurry (q i)) :=
    (measurable_cellSource h b hb i).sub (measurable_cellSource h c hc i)
  have hcσ : Measurable (regularizedCoeff η) := by unfold regularizedCoeff; fun_prop
  have hσm (i : ℤ) : Measurable (Function.uncurry (σ i)) :=
    ((hcσ.comp (hYm i)).sub (hcσ.comp (hUm i))).const_mul _
  have hσ (i : ℤ) (s : ℝ) (_ : s ∈ Icc 0 T) : ∀ᵐ ω ∂P, |σ i s ω| ≤ L * |d i s ω| :=
    Eventually.of_forall fun ω => abs_normalize_regularized_gap_le hη (Y i s ω) (U i s ω)
  have hq (i : ℤ) (s : ℝ) (ω : Ω) := cellSource_estimates hh b c hb hc hB hC horder i s ω
  obtain ⟨M, hM⟩ := gap_firstMoment hT W f g b c u v hu hv Y U hY hU
  have hdc : ∀ᵐ ω ∂P, ∀ i, ContinuousOn (fun t => d i t ω) (Icc 0 T) := by
    filter_upwards [hYc, hUc] with ω hYω hUω
    exact fun i => (hYω i).sub (hUω i)
  have hz := ae_nonneg_of_smooth_test ha hL d q σ (fun i => f i - g i)
    (fun i => sub_nonneg.mpr (hf i)) hd hM hdc
    (fun i s _ => Eventually.of_forall fun ω => (hq i s ω).1) hσ
    (fun ε hε => integrable_smoothTestRate hε ha hL d q σ hd hqm hσm hM
      (fun i s _ => Eventually.of_forall fun ω => (hq i s ω).2) hσ) hTest
  exact hz.mono fun ω hω i t ht => sub_nonneg.mp (hω i t ht)

end SBM.SelectionLatticeCoordinate
