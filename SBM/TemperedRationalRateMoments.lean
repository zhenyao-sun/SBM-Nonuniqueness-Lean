import SBM.TemperedLimitTestedNoiseCross
import SBM.TemperedTestFourthMoments

open MeasureTheory Set

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The fourth moment of a time-integrated rational spatial test is
controlled by the field's pointwise fourth moments. -/
theorem testedPathRationalRate_fourthMoment
    (A : Ω → TemperedPathSpace) (hA : Measurable A) (k : ℕ)
    {T t : ℝ} (ht : t ∈ Icc 0 T)
    {φ θ : ℝ → ℝ} (hφ : Continuous φ) (hθ : Continuous θ)
    {K M : ℝ} (hM : 0 ≤ M) (hK : ∀ x, |φ x| ≤ K)
    (hθb : ∀ z, θ z ^ 4 ≤ 1 + z ^ 4)
    (hField : ∀ s ∈ Icc 0 T, ∀ x,
      Integrable (fun ω => (A ω).testedValue s x ^ 4) P ∧
        (∫ ω, (A ω).testedValue s x ^ 4 ∂P) ≤ M) :
    let a : ℝ := (rationalSpatialEndpoints k).1
    let b : ℝ := (rationalSpatialEndpoints k).2
    let Y (ω : Ω) := testedPathTimeIntegral θ (rationalSpatialTest k φ) t (A ω)
    Integrable (fun ω => Y ω ^ 4) P ∧
      (∫ ω, Y ω ^ 4 ∂P) ≤ T ^ 4 * ((max (b - a) 0) ^ 4 * (K ^ 4 * (1 + M))) := by
  intro a b Y
  let χ := rationalSpatialTest k φ
  have hχm : Measurable χ := hφ.measurable.indicator measurableSet_Ioc
  have hχs (x : ℝ) (hx : x ∉ Icc a b) : χ x = 0 :=
    indicator_of_notMem (fun h => hx (Ioc_subset_Icc_self h)) _
  have hχB (x : ℝ) : |χ x| ≤ K := by
    change |(Ioc a b).indicator φ x| ≤ K
    rcases em (x ∈ Ioc a b) with h | h
    · simpa only [indicator_of_mem h] using hK x
    · simp only [indicator_of_notMem h, abs_zero]
      exact (abs_nonneg _).trans (hK x)
  have hL (s : ℝ) (hs : s ∈ Icc 0 t) (x : ℝ) :
      Integrable (fun ω => θ ((A ω).testedValue s x) ^ 4) P ∧
        (∫ ω, θ ((A ω).testedValue s x) ^ 4 ∂P) ≤ 1 + M := by
    obtain ⟨hI, hB⟩ := hField s ⟨hs.1, hs.2.trans ht.2⟩ x
    have hMeas : Measurable (fun ω => θ ((A ω).testedValue s x) ^ 4) :=
      (hθ.comp (TemperedPathSpace.continuous_testedValue.comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const)))).pow 4 |>.measurable.comp hA
    have hDom := (integrable_const (1 : ℝ)).add hI
    have hInt := hDom.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hθb _)
    refine ⟨hInt, (integral_mono hInt hDom fun ω => hθb _).trans ?_⟩
    change (∫ ω, (1 : ℝ) + (A ω).testedValue s x ^ 4 ∂P) ≤ 1 + M
    rw [integral_add (integrable_const _) hI]
    simpa using add_le_add_left hB 1
  have hP (s : ℝ) (hs : s ∈ Icc 0 t) :=
    testedPathPairing_fourthMoment_of_measurable A hA s hθ hχm hχs hχB
      (by linarith : 0 ≤ 1 + M) (fun x _ => hL s hs x)
  have hPair : Measurable (fun p : TemperedPathSpace × ℝ => testedPathPairing θ χ p.1 p.2) :=
    (continuous_testedPathPairing_indicator_Ioc hθ hφ a b).measurable
  have h := testedPathTimeIntegral_fourthMoment_of_measurable_pairing A hA t hPair (by positivity) hP
  rw [max_eq_left ht.1] at h
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 4) (by positivity))⟩

end SBM
