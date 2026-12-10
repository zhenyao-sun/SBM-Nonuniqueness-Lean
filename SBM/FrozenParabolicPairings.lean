import SBM.SelectionSourceRescale

open MeasureTheory

namespace SBM

open SBM.SelectionSourceBudget

private theorem integral_centered_scale (g : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (∫ y, g (x + h * y)) = h⁻¹ * ∫ y, g y := by
  rw [Measure.integral_comp_mul_left (fun y : ℝ => g (x + y)),
    integral_add_left_eq_self g x, abs_of_nonneg (inv_nonneg.mpr hh.le), smul_eq_mul]

/-- The gap mass and tested gap both pick up the same parabolic mass
factor, so their normalization uses the physical gap mass divided by m. -/
theorem frozen_parabolic_tested_gap {m : ℝ} (hm : 0 < m) (s x r : ℝ)
    (u v : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) :
    (∫ y, φ y * (rescaledField m s x u r y - rescaledField m s x v r y)) =
      (∫ y, φ ((y - x) / Real.sqrt m) * (u (s + m * r, y) - v (s + m * r, y))) / m := by
  let h := Real.sqrt m
  have hh : 0 < h := Real.sqrt_pos.mpr hm
  have hInv (y : ℝ) : (x + h * y - x) / h = y := by field_simp; ring
  let g (y : ℝ) := φ ((y - x) / h) * (u (s + m * r, y) - v (s + m * r, y))
  have he (y : ℝ) : φ y * (rescaledField m s x u r y - rescaledField m s x v r y) =
      g (x + h * y) / h := by
    simp only [rescaledField, h, g, ← sub_div]
    rw [show (x + Real.sqrt m * y - x) / Real.sqrt m = y from hInv y]
    ring
  simp_rw [he]
  rw [integral_div, integral_centered_scale g hh, inv_mul_eq_div, div_div]
  have hsq : h * h = m := Real.mul_self_sqrt hm.le
  rw [hsq]

/-- The spatial bracket of the rescaled normalized gap is m times the
physical bracket with the centered, dilated test. -/
theorem frozen_parabolic_gap_bracket {m z : ℝ} (hm : 0 < m) (hz : 0 < z)
    (s x r η : ℝ) (u v : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) :
    (∫ y, φ y ^ 2 *
      (regularizedCoeff (η / Real.sqrt m) (rescaledField m s x u r y) -
        regularizedCoeff (η / Real.sqrt m) (rescaledField m s x v r y)) ^ 2) / (z / m) ^ 2 =
      m * ((∫ y, φ ((y - x) / Real.sqrt m) ^ 2 *
        (regularizedCoeff η (u (s + m * r, y)) - regularizedCoeff η (v (s + m * r, y))) ^ 2) / z ^ 2) := by
  let h := Real.sqrt m
  have hh : 0 < h := Real.sqrt_pos.mpr hm
  have hInv (y : ℝ) : (x + h * y - x) / h = y := by field_simp; ring
  let g (y : ℝ) := φ ((y - x) / h) ^ 2 *
    (regularizedCoeff η (u (s + m * r, y)) - regularizedCoeff η (v (s + m * r, y))) ^ 2
  have he (y : ℝ) : φ y ^ 2 *
      (regularizedCoeff (η / Real.sqrt m) (rescaledField m s x u r y) -
        regularizedCoeff (η / Real.sqrt m) (rescaledField m s x v r y)) ^ 2 =
      g (x + h * y) / h := by
    have hscale (f : ℝ × ℝ → ℝ) :
        regularizedCoeff η (f (s + m * r, x + h * y)) =
          Real.sqrt h * regularizedCoeff (η / h) (rescaledField m s x f r y) :=
      regularizedCoeff_amplitude_scale hh η _
    dsimp only [g]
    rw [hInv, hscale u, hscale v, ← mul_sub, mul_pow, Real.sq_sqrt hh.le]
    unfold h
    field_simp
  simp_rw [he]
  rw [integral_div, integral_centered_scale g hh, inv_mul_eq_div]
  have hsq : h * h = m := Real.mul_self_sqrt hm.le
  rw [show (∫ y, g y) / h / h = (∫ y, g y) / m from by rw [div_div, hsq]]
  change (∫ y, g y) / m / (z / m) ^ 2 = m * ((∫ y, g y) / z ^ 2)
  field_simp

end SBM
