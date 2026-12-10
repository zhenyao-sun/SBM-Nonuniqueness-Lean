import SBM.WhiteNoiseWeightedProcess
import SBM.WhiteNoiseWeightLimit
import SBM.SelectionBrownianSource

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

/-- A deterministic unit spatial L² weight applied to the supplied white
noise yields a continuous adapted Brownian coordinate on the prescribed
interval, starting at zero. Its increments are independent of that noise
basis's filtration at their left endpoint. -/
theorem WhiteNoise.exists_spatialBrownian_with_walsh
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    {w : ℝ → ℝ} (hw : Measurable w) (hL : MemLp w 2 volume) (hunit : (∫ y, w y ^ 2) = 1) :
    ∃ Y : ℝ → Ω → ℝ, (∀ t ≥ 0, Measurable[F.filtration t] (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧ Y r =ᵐ[P] 0 ∧
      ∀ s (hs : s ∈ Icc r T), ∀ t ∈ Icc r T, ∀ hst : s ≤ t,
        (Y t - Y s) =ᵐ[P] (W.walshIntegral.integral
          (PredictableL2.ofSpatialWeight (hr.trans hs.1) hst hw hL) : Ω → ℝ) ∧
        HasLaw (Y t - Y s) (gaussianReal 0 (t - s).toNNReal) P ∧
        Indep ((borel ℝ).comap (Y t - Y s)) (F.filtration s) P := by
  obtain ⟨Y, hY, hYcont, hY₀, hinc⟩ := W.exists_continuous_spatialWeightProcess hr hrT hw hL
  refine ⟨Y, hY, hYcont, hY₀, ?_⟩
  intro s hs t ht hst
  obtain ⟨hlaw, hI⟩ := W.spatialWeight_law_indep (hr.trans hs.1) hst hw hL
  have heq := hinc s hs t ht hst
  exact ⟨heq, by simpa only [hunit, mul_one] using hlaw.congr heq, indep_comap_of_ae_eq hI heq⟩

/-- A deterministic unit spatial L² weight yields a continuous Brownian
coordinate adapted to the white-noise basis. -/
theorem WhiteNoise.exists_spatialBrownian
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T)
    {w : ℝ → ℝ} (hw : Measurable w) (hL : MemLp w 2 volume) (hunit : (∫ y, w y ^ 2) = 1) :
    ∃ Y : ℝ → Ω → ℝ, (∀ t ≥ 0, Measurable[F.filtration t] (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧ Y r =ᵐ[P] 0 ∧
      ∀ s ∈ Icc r T, ∀ t ∈ Icc r T, s ≤ t →
        HasLaw (Y t - Y s) (gaussianReal 0 (t - s).toNNReal) P ∧
        Indep ((borel ℝ).comap (Y t - Y s)) (F.filtration s) P := by
  obtain ⟨Y, hY, hc, hY₀, hinc⟩ := W.exists_spatialBrownian_with_walsh hr hrT hw hL hunit
  exact ⟨Y, hY, hc, hY₀, fun s hs t ht hst => (hinc s hs t ht hst).2⟩

/-- The archived parabolic source bump can be used directly as a Brownian
coordinate of the supplied space-time white noise. -/
theorem WhiteNoise.exists_sourceBumpBrownian
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {s m : ℝ} (hs : 0 ≤ s) (hm : 0 < m)
    (x : ℝ) {w : ℝ → ℝ} (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1) :
    ∃ Y : ℝ → Ω → ℝ, (∀ t ≥ 0, Measurable[F.filtration t] (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧ Y s =ᵐ[P] 0 ∧
      (∀ t ∈ Icc s (s + m), ∀ u ∈ Icc s (s + m), t ≤ u →
        HasLaw (Y u - Y t) (gaussianReal 0 (u - t).toNNReal) P ∧
        Indep ((borel ℝ).comap (Y u - Y t)) (F.filtration t) P) ∧
      (∀ D > 0, P.real {ω | ∃ t ∈ Icc s (s + m), D * Real.sqrt m ≤ |Y t ω|} ≤ 1 / D ^ 2) := by
  let b := SelectionSourceBudget.sourceBump m x w
  have hbm : Measurable b := by
    unfold b SelectionSourceBudget.sourceBump
    exact (hw.comp (by fun_prop)).const_mul _
  have hbu : (∫ y, b y ^ 2) = 1 :=
    (SelectionBrownianSource.integral_sourceBump_sq hm x w).trans hunit
  have hL : MemLp b 2 volume := by
    apply (memLp_two_iff_integrable_sq hbm.aestronglyMeasurable).mpr
    by_contra hn
    rw [integral_undef hn] at hbu
    exact zero_ne_one hbu
  obtain ⟨Y, hY, hYcont, hY₀, hinc⟩ :=
    W.exists_spatialBrownian hs (le_add_of_nonneg_right hm.le) hbm hL hbu
  refine ⟨Y, hY, hYcont, hY₀, hinc, fun D hD => ?_⟩
  exact SelectionBrownianMaximal.brownian_interval_crossing_le hm hD hY₀
    (Filter.Eventually.of_forall fun ω => (hYcont ω).continuousOn)
    (fun t ht => (hY t (hs.trans ht.1)).stronglyMeasurable)
    (fun t ht u hu htu => (hinc t ht u hu htu).1)
    (fun t ht u hu htu => (hinc t ht u hu htu).2)

end SBM
