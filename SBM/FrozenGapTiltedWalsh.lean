import SBM.FrozenGapDensityTail
import SBM.SelectionReciprocalPrimitive

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Build the terminal likelihood and its lower stop from the actual
continuous gap Walsh representation. Under that likelihood every
stopped Walsh test has the reciprocal mass drift on the selected
event, and zero added drift elsewhere. -/
theorem WhiteNoise.exists_frozen_gap_tiltedWalsh (W : WhiteNoise F)
    {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (k : PredictableL2 F)
    (hk : ∀ z, z.2.1 ∈ Ioc 0 a → k.val z = 0)
    {M : ℝ → Ω → ℝ} (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hM₀ : ∀ t ω, 0 ≤ M t ω)
    (hMm : ∀ t ≥ a, Measurable[F.filtration t] (M t))
    (hMw : ∀ t ∈ Icc a T, M t =ᵐ[P] fun ω => M a ω + W.walshProcess k t ω)
    {A : Set Ω} (hA : MeasurableSet[F.filtration a] A)
    {ε δ : ℝ} (hε : 0 < ε) (hStart : ∀ ω ∈ A, ε ≤ M a ω) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    let ℱ : Filtration (Icc a T) mΩ := ⟨fun t => F.filtration t, fun _ _ h => F.filtration.mono h,
      fun t => F.filtration.le t⟩
    ∃ (D : ℝ → Ω → ℝ) (τ : Ω → ℝ) (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω),
      (∀ ω, τ ω ∈ Icc a T) ∧
      (∀ ω r, r ∈ Icc a (τ ω) → δ ≤ D r ω) ∧
      (∀ t ∈ Icc a T, ∀ ω ∈ A, D t ω = M t ω / M a ω) ∧
      Martingale (fun r : Icc a T => D r) ℱ P ∧
      (∀ ω, 0 ≤ D T ω) ∧ (∫ ω, D T ω ∂P) = 1 ∧
      (likelihoodMeasure P (D T)).real {ω | τ ω < T} ≤ 2 * δ ∧
      ∀ g : PredictableL2 F,
        let X := g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)
        Martingale (fun t : Icc a T => fun ω => W.walshProcess X t ω -
          ∫ r in a..(t : ℝ), A.indicator (fun ω' => k.crossRate X ω' r / M r ω') ω)
          ℱ (likelihoodMeasure P (D T)) := by
  intro ℱ
  obtain ⟨D, hD₀, hDa, hDc, hDmass, hDnoise, hDpred, hDmart, hMean⟩ :=
    W.exists_frozen_gap_density ha haT k hMc hM₀ hMm hMw hA hε hStart
  obtain ⟨τ, hτ, hτB, hCap, hHit⟩ := exists_frozen_gap_lower_stop haT hδ₁ (hDa a le_rfl)
    (fun t ht => (hDmart.1 ⟨t, ht⟩).measurable) hDc
  have hτ₀ (ω : Ω) : 0 ≤ τ ω := ha.trans (hτB ω).1
  have hDown := frozen_density_lower_stop_bound (F := F) haT hδ (funext (hDa a le_rfl))
    hD₀ hDc hDmart (hMean T ⟨haT, le_rfl⟩) hτB hHit
  refine ⟨D, τ, hτ, hτ₀, hτB, hCap, hDmass, hDmart, hD₀ T, hMean T ⟨haT, le_rfl⟩, hDown, ?_⟩
  intro g
  let X := g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)
  let c := A.indicator (fun ω => (M a ω)⁻¹)
  have hc : StronglyMeasurable[F.filtration a] c := ((hMm a le_rfl).inv.indicator hA).stronglyMeasurable
  have hC (ω : Ω) : ‖c ω‖ ≤ ε⁻¹ := by
    by_cases hω : ω ∈ A
    · have hp : 0 < M a ω := hε.trans_le (hStart ω hω)
      simp only [c, indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
      exact (inv_le_inv₀ hp hε).2 (hStart ω hω)
    · simp [c, hω, hε.le]
  have hPrefix (t : ℝ) (ht : t ∈ Icc a T) :
      Measurable[(F.filtration t).prod (borel ℝ)]
        (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0) := by
    have hH := F.measurable_history (ha.trans ht.1) (fun ω r _ => D r ω) hDpred
    letI : MeasurableSpace Ω := F.filtration t
    have hMap : Measurable (fun z : Ω × ℝ => (z.1, z.2, (0 : ℝ))) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    exact hH.comp hMap
  have hRate0 (ω : Ω) (r : ℝ) (hr : τ ω < r) : k.crossRate X ω r = 0 := by
    unfold PredictableL2.crossRate
    simp [X, PredictableL2.restrict, Set.indicator_of_notMem, hr.not_ge]
  have hCut : ∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)),
      c z.1 * k.crossRate X z.1 z.2 ≠ 0 → δ ≤ D z.2 z.1 := by
    have hTime : ∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)), z.2 ∈ Ioc a T :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2
        (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hTime] with z hz hn
    have hrs : z.2 ≤ τ z.1 := le_of_not_gt fun h => hn (by rw [hRate0 z.1 z.2 h, mul_zero])
    exact hCap z.1 z.2 ⟨hz.1.le, hrs⟩
  have hTilt := W.frozenGap_test_tilted ha haT X k hk hc hC (hD₀ T) (hMean T ⟨haT, le_rfl⟩)
    hPrefix hDnoise hδ hCut hDmart
  have hRate (t : Icc a T) (ω : Ω) :
      (∫ r in a..(t : ℝ), c ω * k.crossRate X ω r / D r ω) =
        ∫ r in a..(t : ℝ), A.indicator (fun ω' => k.crossRate X ω' r / M r ω') ω := by
    rw [intervalIntegral.integral_of_le t.property.1, intervalIntegral.integral_of_le t.property.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω, show c ω = (M a ω)⁻¹ from indicator_of_mem hω _,
        hDmass r ⟨hr.1.le, hr.2.trans t.property.2⟩ ω hω]
      have hn : M a ω ≠ 0 := (hε.trans_le (hStart ω hω)).ne'
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      calc
        _ = ((M a ω)⁻¹ * M a ω) * (k.crossRate X ω r * (M r ω)⁻¹) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hn, one_mul]
    · rw [indicator_of_notMem hω, show c ω = 0 from indicator_of_notMem hω _, zero_mul, zero_div]
  convert hTilt using 1
  funext t ω
  rw [hRate]

end SBM
