import SBM.TemperedTestFourthMoments

open MeasureTheory Set

namespace SBM

attribute [local irreducible] TemperedPathSpace.testedValue

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]

/-- The path drift has a uniform fourth-moment bound from the pointwise
field fourth moments on the slab. The same bound applies to every law
with the specified pointwise estimates. -/
theorem testedPathDrift_fourthMoment
    (A : Ω → TemperedPathSpace) (hA : Measurable A) {T t : ℝ} (ht : t ∈ Icc 0 T)
    {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ)
    {R B C M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hφs : ∀ x ∉ Icc (-R) R, φ x = 0) (hψs : ∀ x ∉ Icc (-R) R, ψ x = 0)
    (hB : ∀ x, |φ x| ≤ B) (hC : ∀ x, |ψ x| ≤ C)
    (hField : ∀ s ∈ Icc 0 T, ∀ x,
      Integrable (fun ω => (A ω).testedValue s x ^ 4) P ∧
        (∫ ω, (A ω).testedValue s x ^ 4 ∂P) ≤ M)
    (initial : ℝ) :
    let bound := 8 * (8 * ((2 * R) ^ 4 * (B ^ 4 * M) + initial ^ 4) +
      (1 / 2 : ℝ) ^ 4 * (T ^ 4 * ((2 * R) ^ 4 * (C ^ 4 * M))))
    Integrable (fun ω => testedPathDrift φ ψ initial t (A ω) ^ 4) P ∧
      (∫ ω, testedPathDrift φ ψ initial t (A ω) ^ 4 ∂P) ≤ bound := by
  intro bound
  let X (ω : Ω) := testedPathPairing id φ (A ω) t
  let Y (ω : Ω) := testedPathTimeIntegral id ψ t (A ω)
  have hWidth : max (R - -R) 0 = 2 * R := by rw [max_eq_left (by linarith)]; ring
  have hX := testedPathPairing_fourthMoment A hA t continuous_id hφ hφs hB hM
    (fun x _ => by simpa only [id_eq] using hField t ht x)
  rw [hWidth] at hX
  have hY (s : ℝ) (hs : s ∈ Icc 0 t) :=
    testedPathPairing_fourthMoment A hA s continuous_id hψ hψs hC hM (fun x _ => by
      simpa only [id_eq] using hField s ⟨hs.1, hs.2.trans ht.2⟩ x)
  have hY' := testedPathTimeIntegral_fourthMoment A hA t continuous_id hψ hψc
    (by positivity : 0 ≤ (max (R - -R) 0) ^ 4 * (C ^ 4 * M)) hY
  rw [hWidth, max_eq_left ht.1] at hY'
  have hXm : Measurable X :=
    (continuous_testedPathPairing continuous_id hφ hφc).measurable.comp (hA.prodMk measurable_const)
  have hYm : Measurable Y := (continuous_testedPathTimeIntegral continuous_id hψ hψc t).measurable.comp hA
  have hInitPow : (-initial) ^ 4 = initial ^ 4 := by ring
  have hInitial : Integrable (fun _ : Ω => (-initial) ^ 4) P ∧
      (∫ _ : Ω, (-initial) ^ 4 ∂P) ≤ initial ^ 4 := ⟨integrable_const _, by simp [hInitPow]⟩
  have h₁ := fourthMoment_add hXm (measurable_const (a := -initial)) hX hInitial
  have h₂ : Integrable (fun ω => (-(1 / 2) * Y ω) ^ 4) P ∧
      (∫ ω, (-(1 / 2) * Y ω) ^ 4 ∂P) ≤ (1 / 2 : ℝ) ^ 4 * (T ^ 4 * ((2 * R) ^ 4 * (C ^ 4 * M))) := by
    simp only [mul_pow, show (-(1 / 2) : ℝ) ^ 4 = (1 / 2 : ℝ) ^ 4 by norm_num]
    refine ⟨hY'.1.const_mul _, ?_⟩
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left (hY'.2.trans ?_) (by positivity)
    simpa only [mul_pow] using
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 4)
        (show 0 ≤ (2 * R) ^ 4 * (C ^ 4 * M) by positivity)
  have hAll := fourthMoment_add (hXm.add measurable_const) (hYm.const_mul (-(1 / 2))) h₁ h₂
  simpa only [testedPathDrift, X, Y, sub_eq_add_neg, neg_mul] using hAll

end SBM
