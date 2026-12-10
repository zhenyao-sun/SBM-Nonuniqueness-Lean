import SBM.TestedFourthMoment
import SBM.TemperedTestFunctionals

open MeasureTheory Set Filter

namespace SBM

attribute [local irreducible] TemperedPathSpace.testedValue

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]

set_option maxHeartbeats 1500000 in
/-- A bounded spatial test supported on a finite interval has a uniform
fourth moment whenever the transformed field does at each tested point. -/
theorem testedPathPairing_fourthMoment_of_measurable
    (A : Ω → TemperedPathSpace) (hA : Measurable A) (t : ℝ)
    {θ φ : ℝ → ℝ} (hθ : Continuous θ) (hφ : Measurable φ)
    {L R B M : ℝ} (hφ₀ : ∀ x ∉ Icc L R, φ x = 0) (hB : ∀ x, |φ x| ≤ B) (hM : 0 ≤ M)
    (h : ∀ x ∈ Icc L R, Integrable (fun ω => θ ((A ω).testedValue t x) ^ 4) P ∧
      (∫ ω, θ ((A ω).testedValue t x) ^ 4 ∂P) ≤ M) :
    Integrable (fun ω => testedPathPairing θ φ (A ω) t ^ 4) P ∧
      (∫ ω, testedPathPairing θ φ (A ω) t ^ 4 ∂P) ≤ (max (R - L) 0) ^ 4 * (B ^ 4 * M) := by
  let ν := (volume : Measure ℝ).restrict (Icc L R)
  let f (z : Ω × ℝ) := φ z.2 * θ ((A z.1).testedValue t z.2)
  have hV : Measurable (fun p : TemperedPathSpace × (ℝ × ℝ) => p.1.testedValue p.2.1 p.2.2) :=
    TemperedPathSpace.continuous_testedValue.measurable
  have hPath : Measurable (fun z : Ω × ℝ => (A z.1, t, z.2)) :=
    (hA.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  have hf : Measurable f :=
    (hφ.comp measurable_snd).mul (hθ.measurable.comp (hV.comp hPath))
  letI : IsFiniteMeasure ν := ⟨by simp only [ν, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_lt_top]⟩
  have hfMom (x : ℝ) :
      Integrable (fun ω => f (ω, x) ^ 4) P ∧ (∫ ω, f (ω, x) ^ 4 ∂P) ≤ B ^ 4 * M := by
    by_cases hx : x ∈ Icc L R
    · have hxM := h x hx
      simp only [f, mul_pow]
      refine ⟨hxM.1.const_mul _, ?_⟩
      rw [integral_const_mul]
      have hpow : φ x ^ 4 ≤ B ^ 4 := by
        have hp := pow_le_pow_left₀ (abs_nonneg (φ x)) (hB x) 4
        simpa only [pow_abs, abs_of_nonneg (by positivity : 0 ≤ φ x ^ 4)] using hp
      exact mul_le_mul hpow hxM.2 (integral_nonneg fun _ => by positivity) (by positivity)
    · simp [f, hφ₀ x hx, mul_nonneg (pow_nonneg (show 0 ≤ B from (abs_nonneg _).trans (hB x)) _) hM]
  have hResult := testedIntegral_fourthMoment (ν := ν) f hf hfMom
  have hMass : ν.real univ = max (R - L) 0 := by
    change ((volume : Measure ℝ).restrict (Icc L R)).real univ = _
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal']
  have hEq (ω : Ω) : (∫ x, f (ω, x) ∂ν) = testedPathPairing θ φ (A ω) t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [f, hφ₀ x hx]
  simpa only [hEq, hMass] using hResult

theorem testedPathPairing_fourthMoment
    (A : Ω → TemperedPathSpace) (hA : Measurable A) (t : ℝ)
    {θ φ : ℝ → ℝ} (hθ : Continuous θ) (hφ : Continuous φ)
    {L R B M : ℝ} (hφ₀ : ∀ x ∉ Icc L R, φ x = 0) (hB : ∀ x, |φ x| ≤ B) (hM : 0 ≤ M)
    (h : ∀ x ∈ Icc L R, Integrable (fun ω => θ ((A ω).testedValue t x) ^ 4) P ∧
      (∫ ω, θ ((A ω).testedValue t x) ^ 4 ∂P) ≤ M) :
    Integrable (fun ω => testedPathPairing θ φ (A ω) t ^ 4) P ∧
      (∫ ω, testedPathPairing θ φ (A ω) t ^ 4 ∂P) ≤ (max (R - L) 0) ^ 4 * (B ^ 4 * M) :=
  testedPathPairing_fourthMoment_of_measurable A hA t hθ hφ.measurable hφ₀ hB hM h

set_option maxHeartbeats 1500000 in
omit [OpensMeasurableSpace TemperedPathSpace] in
/-- Integrating the same compact spatial pairing over a finite time
interval preserves a quantitative fourth-moment bound. -/
theorem testedPathTimeIntegral_fourthMoment_of_measurable_pairing
    (A : Ω → TemperedPathSpace) (hA : Measurable A) (T : ℝ)
    {θ φ : ℝ → ℝ}
    (hF : Measurable (fun p : TemperedPathSpace × ℝ => testedPathPairing θ φ p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc 0 T, Integrable (fun ω => testedPathPairing θ φ (A ω) t ^ 4) P ∧
      (∫ ω, testedPathPairing θ φ (A ω) t ^ 4 ∂P) ≤ M) :
    Integrable (fun ω => testedPathTimeIntegral θ φ T (A ω) ^ 4) P ∧
      (∫ ω, testedPathTimeIntegral θ φ T (A ω) ^ 4 ∂P) ≤ (max T 0) ^ 4 * M := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 T)
  let f (z : Ω × ℝ) := if z.2 ∈ Icc 0 T then testedPathPairing θ φ (A z.1) z.2 else 0
  have hf : Measurable f :=
    Measurable.ite (measurable_snd measurableSet_Icc)
      (hF.comp ((hA.comp measurable_fst).prodMk measurable_snd)) measurable_const
  letI : IsFiniteMeasure ν := ⟨by simp only [ν, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_lt_top]⟩
  have hfMom (t : ℝ) :
      Integrable (fun ω => f (ω, t) ^ 4) P ∧ (∫ ω, f (ω, t) ^ 4 ∂P) ≤ M := by
    by_cases ht : t ∈ Icc 0 T
    · simpa only [f, ht, if_true] using h t ht
    · simp only [f, if_neg ht, zero_pow (by decide : (4 : ℕ) ≠ 0), integrable_zero, integral_zero,
        true_and, hM]
  have hResult := testedIntegral_fourthMoment (ν := ν) f hf hfMom
  have hMass : ν.real univ = max T 0 := by
    change ((volume : Measure ℝ).restrict (Icc 0 T)).real univ = _
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal', sub_zero]
  have hEq (ω : Ω) : (∫ t, f (ω, t) ∂ν) = testedPathTimeIntegral θ φ T (A ω) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact if_pos ht
  simpa only [hEq, hMass] using hResult

theorem testedPathTimeIntegral_fourthMoment
    (A : Ω → TemperedPathSpace) (hA : Measurable A) (T : ℝ)
    {θ φ : ℝ → ℝ} (hθ : Continuous θ) (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc 0 T, Integrable (fun ω => testedPathPairing θ φ (A ω) t ^ 4) P ∧
      (∫ ω, testedPathPairing θ φ (A ω) t ^ 4 ∂P) ≤ M) :
    Integrable (fun ω => testedPathTimeIntegral θ φ T (A ω) ^ 4) P ∧
      (∫ ω, testedPathTimeIntegral θ φ T (A ω) ^ 4 ∂P) ≤ (max T 0) ^ 4 * M :=
  testedPathTimeIntegral_fourthMoment_of_measurable_pairing A hA T
    (continuous_testedPathPairing hθ hφ hs).measurable hM h

end SBM
