import SBM.FrozenParabolicPairings

open MeasureTheory

namespace SBM

open SBM.SelectionSourceBudget

/-- The physical spatial test on a rescaled slab has second derivative
equal to the centered unit test's second derivative divided by m. -/
theorem deriv_deriv_centered_parabolic_test
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {m : ℝ} (hm : 0 < m) (x : ℝ) :
    deriv (deriv (fun y => φ ((y - x) / Real.sqrt m))) =
      fun y => deriv (deriv φ) ((y - x) / Real.sqrt m) / m := by
  let h := Real.sqrt m
  let f (y : ℝ) := (y - x) / h
  have hh : 0 < h := Real.sqrt_pos.mpr hm
  have hf (y : ℝ) : HasDerivAt f (1 / h) y := ((hasDerivAt_id y).sub_const x).div_const h
  have hφ' : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  have h₁ : deriv (fun y => φ (f y)) = fun y => deriv φ (f y) / h := by
    funext y
    have he := (((hφ.differentiable (by decide) (f y)).hasDerivAt).comp y (hf y)).deriv
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using he
  change deriv (deriv (fun y => φ (f y))) = _
  rw [h₁]
  funext y
  have he := ((((hφ'.differentiable (by decide) (f y)).hasDerivAt).comp y (hf y)).div_const h).deriv
  have hmul : h * h = m := Real.mul_self_sqrt hm.le
  simpa only [Function.comp_def, mul_one_div, div_div, hmul] using he

/-- On the unit clock the drift of a parabolically rescaled test is m
times its physical normalized generator, with no extra amplitude. -/
theorem frozen_parabolic_gap_generator
    {m z : ℝ} (hm : 0 < m) (hz : 0 < z) (s x r : ℝ)
    (u v : ℝ × ℝ → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (∫ y, deriv (deriv φ) y * (rescaledField m s x u r y - rescaledField m s x v r y)) /
      (2 * (z / m)) =
        m * ((∫ y, deriv (deriv (fun y => φ ((y - x) / Real.sqrt m))) y *
          (u (s + m * r, y) - v (s + m * r, y))) / (2 * z)) := by
  rw [frozen_parabolic_tested_gap hm s x r u v (deriv (deriv φ)),
    deriv_deriv_centered_parabolic_test hφ hm x]
  simp only [div_mul_eq_mul_div, integral_div]
  field_simp

end SBM
