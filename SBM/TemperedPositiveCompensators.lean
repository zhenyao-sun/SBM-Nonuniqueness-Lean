import SBM.TemperedTestFunctionals

open MeasureTheory Set

namespace SBM

theorem regularizedCoeff_eq_of_posPart (η z : ℝ) :
    regularizedCoeff η (max z 0) = regularizedCoeff η z := by
  simp [regularizedCoeff]

/-- Both the regularized coefficient and the square root vanish on
nonpositive inputs. -/
theorem sqrt_sub_regularizedCoeff_bounds_real {η z : ℝ} (hη : 0 ≤ η) :
    0 ≤ Real.sqrt z - regularizedCoeff η z ∧
      Real.sqrt z - regularizedCoeff η z ≤ Real.sqrt η := by
  by_cases hz : 0 ≤ z
  · exact sqrt_sub_regularizedCoeff_bounds hη hz
  · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hz), regularizedCoeff, max_eq_right (le_of_not_ge hz)]

theorem sq_regularizedCoeff_eq_posPart_sub {η z : ℝ} (hη : 0 ≤ η) :
    regularizedCoeff η z ^ 2 = max z 0 - 2 * Real.sqrt η * regularizedCoeff η z := by
  simpa only [regularizedCoeff_eq_of_posPart] using regularizedCoeff_sq hη (le_max_right z 0)

noncomputable def testedPathPositiveSquareCompensator (φ : ℝ → ℝ) (T : ℝ) (u : TemperedPathSpace) : ℝ :=
  testedPathTimeIntegral (fun z => max z 0) (fun x => φ x ^ 2) T u

theorem continuous_testedPathPositiveSquareCompensator {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (T : ℝ) :
    Continuous (testedPathPositiveSquareCompensator φ T) :=
  continuous_testedPathTimeIntegral (continuous_id.max continuous_const) (hφ.pow 2)
    (by simpa only [pow_two] using (hφc.mul_left : HasCompactSupport (φ * φ))) T

/-- The square compensator converges to the rate `φ² max(u,0)` on
every real tempered path. -/
theorem testedPathPositiveSquareCompensator_regularization_error {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {T η : ℝ} (hη : 0 ≤ η) (u : TemperedPathSpace) :
    |testedPathPositiveSquareCompensator φ T u -
        testedPathTimeIntegral (fun z => regularizedCoeff η z ^ 2) (fun x => φ x ^ 2) T u| ≤
      (2 * Real.sqrt η) * testedPathTimeIntegral Real.sqrt (fun x => φ x ^ 2) T u := by
  have hσ : Continuous (regularizedCoeff η) :=
    (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub continuous_const
  have hφabs : HasCompactSupport (fun x => φ x ^ 2) :=
    by simpa only [pow_two] using (hφc.mul_left : HasCompactSupport (φ * φ))
  have h := testedPathTimeIntegral_abs_sub_le (continuous_id.max continuous_const)
    (hσ.pow 2) Real.continuous_sqrt (hφ.pow 2) hφabs T (2 * Real.sqrt η) u (fun t _ x => by
      let z := u.testedValue t x
      change |max z 0 - regularizedCoeff η z ^ 2| ≤ 2 * Real.sqrt η * Real.sqrt z
      rw [sq_regularizedCoeff_eq_posPart_sub hη, sub_sub_cancel]
      have hn : 0 ≤ 2 * Real.sqrt η := by positivity
      rw [abs_of_nonneg (mul_nonneg hn (regularizedCoeff_nonneg η z))]
      exact mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (sqrt_sub_regularizedCoeff_bounds_real (z := z) hη).1) hn)
  have hAbs : (fun x => |φ x ^ 2|) = fun x => φ x ^ 2 :=
    funext fun x => abs_of_nonneg (sq_nonneg (φ x))
  simpa only [testedPathPositiveSquareCompensator, hAbs, id_eq] using h

end SBM
