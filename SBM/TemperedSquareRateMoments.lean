import SBM.TemperedPositiveCompensators
import SBM.TemperedTestFourthMoments

open MeasureTheory Set Filter Topology

namespace SBM

attribute [local irreducible] TemperedPathSpace.testedValue

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]

/-- Linear fourth-moment growth of a coefficient gives a quantitative
bound for its time-integrated squared spatial test. -/
theorem testedSquareRate_fourthMoment
    (A : Ω → TemperedPathSpace) (hA : Measurable A) {T t : ℝ} (ht : t ∈ Icc 0 T)
    {φ θ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hθ : Continuous θ)
    {R K M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hφs : ∀ x ∉ Icc (-R) R, φ x = 0) (hK : ∀ x, |φ x| ≤ K)
    (hθb : ∀ z, θ z ^ 4 ≤ 1 + z ^ 4)
    (hField : ∀ s ∈ Icc 0 T, ∀ x,
      Integrable (fun ω => (A ω).testedValue s x ^ 4) P ∧
        (∫ ω, (A ω).testedValue s x ^ 4 ∂P) ≤ M) :
    let Y (ω : Ω) := testedPathTimeIntegral θ (fun x => φ x ^ 2) t (A ω)
    Integrable (fun ω => Y ω ^ 4) P ∧
      (∫ ω, Y ω ^ 4 ∂P) ≤ T ^ 4 * ((2 * R) ^ 4 * ((K ^ 2) ^ 4 * (1 + M))) := by
  intro Y
  have hSquare : HasCompactSupport (fun x => φ x ^ 2) :=
    by simpa only [pow_two] using (hφc.mul_left : HasCompactSupport (φ * φ))
  have hSup (x : ℝ) : |φ x ^ 2| ≤ K ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (φ x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK x) 2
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
    testedPathPairing_fourthMoment A hA s hθ (hφ.pow 2) (L := -R) (R := R)
      (fun x hx => by simp [hφs x hx]) hSup (by linarith : 0 ≤ 1 + M) (fun x _ => hL s hs x)
  have h := testedPathTimeIntegral_fourthMoment A hA t hθ (hφ.pow 2) hSquare (by positivity) hP
  have hWidth : max (R - -R) 0 = 2 * R := by rw [max_eq_left (by linarith)]; ring
  rw [max_eq_left ht.1, hWidth] at h
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 4) (by positivity))⟩

end

theorem posPart_fourth_le (z : ℝ) : max z 0 ^ 4 ≤ 1 + z ^ 4 := by
  rcases le_total z 0 with h | h
  · simp [max_eq_right h, show 0 ≤ 1 + z ^ 4 by positivity]
  · rw [max_eq_left h]
    linarith

theorem sqrt_fourth_le (z : ℝ) : Real.sqrt z ^ 4 ≤ 1 + z ^ 4 := by
  rcases le_total z 0 with h | h
  · simp [Real.sqrt_eq_zero_of_nonpos h, show 0 ≤ 1 + z ^ 4 by positivity]
  · rw [show Real.sqrt z ^ 4 = (Real.sqrt z ^ 2) ^ 2 by ring, Real.sq_sqrt h]
    nlinarith [sq_nonneg (z ^ 2 - 1)]

theorem regularizedCoeff_square_fourth_le {η : ℝ} (hη : 0 ≤ η) (z : ℝ) :
    (regularizedCoeff η z ^ 2) ^ 4 ≤ 1 + z ^ 4 := by
  have hσ := sq_regularizedCoeff_eq_posPart_sub (z := z) hη
  have hB : regularizedCoeff η z ^ 2 ≤ max z 0 := by
    rw [hσ]
    exact sub_le_self _ (mul_nonneg (by positivity) (regularizedCoeff_nonneg η z))
  exact (pow_le_pow_left₀ (sq_nonneg _) hB 4).trans (posPart_fourth_le z)

end SBM
