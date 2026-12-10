import SBM.RegularizedFrozenGapWalsh
import SBM.RegularizedFrozenGapLikelihood
import SBM.SelectionReciprocalCompensation
import SBM.SelectionReciprocalPrimitive

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The product of the random-start likelihood and a Walsh test has
the exact common-noise cross compensator scaled by the initial,
bounded, start-measurable normalization. The test may already be
stopped by restricting its integrand. -/
theorem WhiteNoise.frozenGap_test_product_compensated (W : WhiteNoise F)
    {a T : ℝ} (ha : 0 ≤ a) (g k : PredictableL2 F) {c : Ω → ℝ}
    (hc : StronglyMeasurable[F.filtration a] c) {B : ℝ} (hB : ∀ ω, ‖c ω‖ ≤ B)
    {D : ℝ → Ω → ℝ}
    (hDm : ∀ t ∈ Icc a T, StronglyMeasurable[F.filtration t] (D t))
    (hD : ∀ t ∈ Icc a T,
      D t =ᵐ[P] fun ω => 1 + c ω * W.walshProcess k t ω) :
    let ℱ : Filtration (Icc a T) mΩ := ⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h,
      fun r => F.filtration.le r⟩
    Martingale (fun t : Icc a T => fun ω =>
      D t ω * W.walshProcess g t ω - c ω * k.crossEnergy g t ω) ℱ P := by
  intro ℱ
  let restrictTime (t : Icc a T) : ℝ≥0 := ⟨t, ha.trans t.property.1⟩
  let X (t : Icc a T) := W.walshProcess g t
  let R (t : Icc a T) := W.crossCompensated k g t
  have hX : Martingale X ℱ P := by
    exact ⟨fun t => (W.walshProcess_martingale g).1 (t : ℝ),
      fun s t hs => (W.walshProcess_martingale g).2 (s : ℝ) (t : ℝ) hs⟩
  have hR : Martingale R ℱ P := by
    exact ⟨fun t => (W.crossCompensated_martingale k g).1 (restrictTime t),
      fun s t hs => (W.crossCompensated_martingale k g).2 (restrictTime s) (restrictTime t) hs⟩
  have hcI (t : Icc a T) : Integrable (c * R t) P :=
    (hR.integrable t).bdd_mul ((hc.mono (F.filtration.le a)).aestronglyMeasurable) ⟨B, hB⟩
  have hS : Martingale (fun t : Icc a T => c * R t) ℱ P := by
    refine ⟨fun t => (hc.mono (F.filtration.mono t.property.1)).mul (hR.1 t), fun s t hst => ?_⟩
    refine (condExp_mul_of_stronglyMeasurable_left (hc.mono (F.filtration.mono s.property.1))
      (hcI t) (hR.integrable t)).trans ?_
    filter_upwards [hR.condExp_ae_eq hst] with ω hω
    change (P[R t | ℱ s]) ω = R s ω at hω
    exact congrArg (c ω * ·) hω
  have he (t : Icc a T) :
      (fun ω => D t ω * W.walshProcess g t ω - c ω * k.crossEnergy g t ω) =ᵐ[P]
        X t + c * R t := by
    filter_upwards [hD t t.property] with ω hω
    rw [hω]
    change (1 + c ω * W.walshProcess k t ω) * W.walshProcess g t ω - c ω * k.crossEnergy g t ω =
      W.walshProcess g t ω + c ω * W.crossCompensated k g t ω
    unfold WhiteNoise.crossCompensated
    ring
  have hM := hX.add hS
  have hAdapt (t : Icc a T) : StronglyMeasurable[ℱ t]
      (fun ω => D t ω * W.walshProcess g t ω - c ω * k.crossEnergy g t ω) :=
    ((hDm t t.property).mul (hX.1 t)).sub
      ((hc.mono (F.filtration.mono t.property.1)).mul (k.measurable_crossEnergy g t).stronglyMeasurable)
  exact ⟨hAdapt, fun s t hst =>
    (condExp_congr_ae (he t)).trans ((hM.condExp_ae_eq hst).trans (he s).symm)⟩


omit [IsProbabilityMeasure P] in
/-- The cross rate multiplied by a freeze-measurable coefficient is
jointly measurable on each history prefix. -/
theorem PredictableL2.measurable_history_scaled_crossRate
    (k g : PredictableL2 F) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    {c : Ω → ℝ} (hc : StronglyMeasurable[F.filtration a] c) :
    Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then c z.1 * k.crossRate g z.1 z.2 else 0) := by
  let v : Field Ω := fun ω r x => k.val (ω, r, x) * g.val (ω, r, x)
  have hpred : Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2) :=
    k.predictable.mul g.predictable
  have hHist := F.measurable_history_testedSource (ha.trans hat) v (φ := fun _ => 1) hpred measurable_const
  have hc' := (hc.mono (F.filtration.mono hat)).measurable
  letI : MeasurableSpace Ω := F.filtration t
  convert (hc'.comp measurable_fst).mul hHist using 1
  funext z
  by_cases hz : z.2 ≤ t <;> simp [v, hz, PredictableL2.crossRate]

set_option maxHeartbeats 800000 in
/-- Terminal-likelihood drift compensation for an actual stopped Walsh
test. The test integrand sets its own active interval; the likelihood
need not stop with it. The cutoff is needed only where the cross rate
is nonzero. -/
theorem WhiteNoise.frozenGap_test_tilted (W : WhiteNoise F)
    {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (g k : PredictableL2 F)
    (hk : ∀ z, z.2.1 ∈ Ioc 0 a → k.val z = 0)
    {c : Ω → ℝ} (hc : StronglyMeasurable[F.filtration a] c) {B : ℝ} (hB : ∀ ω, ‖c ω‖ ≤ B)
    {D : ℝ → Ω → ℝ} (hD₀ : ∀ ω, 0 ≤ D T ω) (hMean : (∫ ω, D T ω ∂P) = 1)
    (hDm : ∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0))
    (hD : ∀ t ∈ Icc a T, D t =ᵐ[P] fun ω => 1 + c ω * W.walshProcess k t ω)
    {δ : ℝ} (hδ : 0 < δ)
    (hCut : ∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)),
      c z.1 * k.crossRate g z.1 z.2 ≠ 0 → δ ≤ D z.2 z.1) :
    let ℱ : Filtration (Icc a T) mΩ := ⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h,
      fun r => F.filtration.le r⟩
    Martingale (fun r : Icc a T => D r) ℱ P →
    Martingale (fun t : Icc a T => fun ω => W.walshProcess g t ω -
      ∫ r in a..(t : ℝ), c ω * k.crossRate g ω r / D r ω) ℱ (likelihoodMeasure P (D T)) := by
  intro ℱ hDensity
  let top : Icc a T := ⟨T, haT, le_rfl⟩
  let γ (ω : Ω) (r : ℝ) := c ω * k.crossRate g ω r
  let X := W.walshProcess g
  let C (t : ℝ) (ω : Ω) := c ω * k.crossEnergy g t ω
  have hDm' (t : ℝ) (ht : t ∈ Icc a T) : StronglyMeasurable[F.filtration t] (D t) :=
    hDensity.1 ⟨t, ht⟩
  have hDcond (r : ℝ) (hr : r ∈ Ioc a T) : D r =ᵐ[P] P[D T | F.filtration r] :=
    (hDensity.condExp_ae_eq (i := ⟨r, hr.1.le, hr.2⟩) (j := top) hr.2).symm
  have hTot := k.integrable_crossRate g (s := a) (t := T) ha
  have hγi : Integrable (uncurry γ) (P.prod (volume.restrict (Ioc a T))) :=
    hTot.bdd_mul ((hc.mono (F.filtration.le a)).comp_measurable measurable_fst).aestronglyMeasurable ⟨B, fun z => hB z.1⟩
  have hγm (t : ℝ) (ht : t ∈ Icc a T) : Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then γ z.1 z.2 else 0) :=
    k.measurable_history_scaled_crossRate g ha ht.1 hc
  have hCross (t : ℝ) (ht : t ∈ Icc a T) :
      C t =ᵐ[P] fun ω => ∫ r in a..t, γ ω r := by
    have hI := (k.integrable_crossRate g (s := 0) (t := t) le_rfl).prod_right_ae
    filter_upwards [k.crossEnergy_ae_eq_integral_crossRate g (ha.trans ht.1), hI] with ω hK hI
    have hI' : IntegrableOn (k.crossRate g ω) (Ioc 0 t) := hI
    have hi₀ : IntervalIntegrable (k.crossRate g ω) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2 (hI'.mono_set (Ioc_subset_Ioc_right ht.1))
    have hi₁ : IntervalIntegrable (k.crossRate g ω) volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 (hI'.mono_set (Ioc_subset_Ioc_left ha))
    have hZero : (∫ r in (0 : ℝ)..a, k.crossRate g ω r) = 0 := by
      rw [intervalIntegral.integral_of_le ha]
      have he : (fun r => k.crossRate g ω r) =ᵐ[volume.restrict (Ioc 0 a)] fun _ => 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        simp [PredictableL2.crossRate, fun x => hk (ω, r, x) hr]
      exact (integral_congr_ae he).trans (integral_zero _ _)
    have hSplit := intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁
    rw [hZero, zero_add] at hSplit
    change c ω * k.crossEnergy g t ω = _
    rw [hK, ← hSplit]
    simp only [γ, intervalIntegral.integral_const_mul]
  have hLift := W.frozenGap_test_product_compensated ha g k hc hB
    (D := D) hDm' hD
  obtain ⟨hAdapt, hγadapt, hRecip, hZero⟩ :=
    SelectionReciprocalPrimitive.reciprocal_primitive_inputs_on F.filtration haT hδ
      ((hDensity.1 top).measurable.mono (F.filtration.le T) le_rfl)
      (hDensity.integrable top) hD₀ hMean D γ hDcond hDm hγm hγi hCut
  refine SelectionReciprocalCompensation.martingale_sub_integrated_reciprocal_on F.filtration
    haT hD₀ hMean γ hDensity (fun t _ => (W.walshProcess_martingale g).1 t)
    ?_ hAdapt hγadapt hγi hRecip hZero hCross hLift
  intro t ht
  have hX : Integrable (X t) P := (W.walshProcess_martingale g).integrable t
  have hKX : Integrable (W.walshProcess k T * X t) P :=
    (W.memLp_walshProcess k T).integrable_mul (W.memLp_walshProcess g t)
  have hi := hX.add (hKX.bdd_mul (hc.mono (F.filtration.le a)).aestronglyMeasurable ⟨B, hB⟩)
  refine hi.congr ?_
  filter_upwards [hD T ⟨haT, le_rfl⟩] with ω hω
  simp only [Pi.add_apply, Pi.mul_apply, hω]
  change X t ω + c ω * (W.walshProcess k T ω * X t ω) = (1 + c ω * W.walshProcess k T ω) * X t ω
  ring

end SBM
