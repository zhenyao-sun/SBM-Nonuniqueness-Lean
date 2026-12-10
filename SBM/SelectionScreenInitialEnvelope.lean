import SBM.SelectionTerminalScreenPairing
import SBM.SelectionTwoTimeLaplace

open MeasureTheory Set Finset
open scoped BigOperators

namespace SBM.SelectionScreenInitialEnvelope

open SBM SBM.SelectionLimit SBM.SelectionPacking SBM.SelectionTerminalScreenPairing
open SBM.SelectionTwoTimeLaplace

/-- The exact spatial test paired with the reference field at one scale. -/
noncomputable def gaussianTest (b a x y : ℝ) : ℝ :=
  a⁻¹ * Real.exp (-b * (y-x)^2/a)

/-- The archived screen sums the tests on every scale through the given depth. -/
noncomputable def prefixTest (b : ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ range (k+1), gaussianTest b (dyadicRadius j) x y

private theorem dyadic_pos (k : ℕ) : 0 < dyadicRadius k :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Every intermediate prefix lies in the range of scales allowed by
the strength of the actual proposal grid. -/
theorem grid_inverse_strength_sq_le_radius {N k : ℕ} (hk : k ≤ N) :
    (((Real.sqrt (dyadicRadius N))⁻¹)⁻¹)^2 ≤ dyadicRadius k := by
  rw [inv_inv, Real.sq_sqrt (dyadic_pos N).le]
  unfold dyadicRadius
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hk))

private theorem radius_succ (k : ℕ) : dyadicRadius k = 2 * dyadicRadius (k+1) := by
  unfold dyadicRadius
  push_cast
  rw [show -((k : ℝ) + 1) = -(k : ℝ) + (-1) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
  ring

private theorem exp_polynomial_bound {b z : ℝ} (hb : 0 < b) (hz : 0 ≤ z) :
    Real.exp (-(b*z)) * (1+z)^2 ≤ 2+4/b^2 := calc
  _ ≤ Real.exp (-(b*z)) * (2+2*z^2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (z-1)]) (Real.exp_pos _).le
  _ = 2 * Real.exp (-(b*z)) + (4/b^2) * (Real.exp (-(b*z)) * ((b*z)^2/2)) := by
    field_simp
    ring
  _ ≤ 2 + 4/b^2 := by
    have hsmall : Real.exp (-(b*z)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le hz))
    have hquad : (b*z)^2/2 ≤ Real.exp (b*z) := by
      have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hb.le hz)
      linarith [mul_nonneg hb.le hz]
    have hh := mul_le_mul_of_nonneg_left hquad (Real.exp_pos (-(b*z))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
    exact add_le_add (by linarith) (by simpa using (mul_le_mul_of_nonneg_left hh
      (show 0 ≤ 4/b^2 by positivity)))

private theorem gaussian_rational_bound {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (x y : ℝ) :
    gaussianTest b a x y ≤ (2+4/b^2) * (a/(a+(y-x)^2)^2) := by
  let z := (y-x)^2/a
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have h := exp_polynomial_bound hb hz
  have he : (1+z)^2 = (a+(y-x)^2)^2/a^2 := by
    dsimp [z]
    field_simp
  have hd : 0 < a+(y-x)^2 := by positivity
  rw [he, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos ha)] at h
  have he' : -(b*z) = -b*(y-x)^2/a := by dsimp [z]; ring
  rw [he'] at h
  unfold gaussianTest
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hd)]
  have he'' : a⁻¹ * Real.exp (-b*(y-x)^2/a) * (a+(y-x)^2)^2 =
      (Real.exp (-b*(y-x)^2/a) * (a+(y-x)^2)^2)/a := by ring
  rw [he'', div_le_iff₀ ha]
  exact h.trans_eq (by ring)

private theorem reciprocal_step {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    a/(a+d)^2 ≤ 2 * ((a+d)⁻¹-(2*a+d)⁻¹) := by
  have h₁ : 0 < a+d := by positivity
  have h₂ : 0 < 2*a+d := by positivity
  have hR : (a+d)⁻¹-(2*a+d)⁻¹ = a/((a+d)*(2*a+d)) := by
    field_simp
    ring
  rw [hR, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos h₁) (mul_pos h₁ h₂)]
  have hi := mul_le_mul_of_nonneg_left (show 2*a+d ≤ 2*(a+d) by linarith) (by positivity : 0 ≤ a*(a+d))
  nlinarith only [hi]

private theorem reciprocal_sum (k : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    (∑ j ∈ range (k+1), ((dyadicRadius j+d)⁻¹-(2*dyadicRadius j+d)⁻¹)) ≤
      (dyadicRadius k+d)⁻¹ := by
  induction k with
  | zero =>
      rw [sum_range_one]
      exact sub_le_self _ (by have := dyadic_pos 0; positivity)
  | succ k ih =>
      rw [sum_range_succ]
      have h := add_le_add_right ih
        ((dyadicRadius (k+1)+d)⁻¹-(2*dyadicRadius (k+1)+d)⁻¹)
      rw [← radius_succ k] at h ⊢
      have he : (dyadicRadius k+d)⁻¹ +
          ((dyadicRadius (k+1)+d)⁻¹-(dyadicRadius k+d)⁻¹) = (dyadicRadius (k+1)+d)⁻¹ := by abel
      exact h.trans_eq he

/-- The reciprocal difference telescopes, giving one envelope constant
for every intermediate prefix, including depth zero. -/
theorem prefixTest_le_screenWeight {b : ℝ} (hb : 0 < b) (k : ℕ) (x y : ℝ) :
    prefixTest b k x y ≤ (2*(2+4/b^2)) * screenWeight (dyadicRadius k) 0 0 x y := by
  have hC : 0 ≤ 2+4/b^2 := by positivity
  unfold prefixTest
  calc
    _ ≤ ∑ j ∈ range (k+1), (2*(2+4/b^2)) *
      ((dyadicRadius j+(y-x)^2)⁻¹-(2*dyadicRadius j+(y-x)^2)⁻¹) := by
      refine sum_le_sum fun j _ => (gaussian_rational_bound hb (dyadic_pos j) x y).trans ?_
      exact (mul_le_mul_of_nonneg_left (reciprocal_step (dyadic_pos j) (sq_nonneg (y-x))) hC).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, screenWeight, Real.rpow_zero, one_mul, add_zero, add_zero]
      rw [Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (reciprocal_sum k (sq_nonneg (y-x))) (by positivity)

/-- At a single scale the Gaussian permits the extra positive spatial
decay needed for a depth-independent time integral. -/
theorem gaussianTest_le_screenWeight {b a ζ : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hζ : ζ ≤ 1) (x y : ℝ) :
    gaussianTest b a x y ≤ (2+4/b^2) * screenWeight a 0 ζ x y := by
  apply (gaussian_rational_bound hb ha x y).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let d := a+(y-x)^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : a/d ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hr₀ : 0 < a/d := by positivity
  have h := Real.rpow_le_rpow_of_exponent_ge hr₀ hr hζ
  rw [Real.rpow_one, Real.div_rpow ha.le hd.le] at h
  have he : screenWeight a 0 ζ x y = (a^ζ / d^ζ) / d := by
    unfold screenWeight
    rw [add_zero]
    change _ * d ^ (-(1+ζ)) = _
    rw [Real.rpow_neg hd.le, Real.rpow_add hd, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hd ζ).ne', hd.ne']
  rw [he, pow_two, ← div_div]
  exact div_le_div_of_nonneg_right h hd.le

/-- The terminal test pairs with a weighted field as the actual Gaussian
average, with all integrability supplied by Gaussian domination. -/
theorem gaussianTest_field_integrable {b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (w : WeightedProfile) (x : ℝ) :
    Integrable (fun y => gaussianTest b a x y * fieldValue w y) := by
  let t := a / (2*b)
  have ht : 0 < t := by dsimp [t]; positivity
  refine ((integrable_heatKernel_fieldValue w ht x).const_mul
    (a⁻¹ * Real.sqrt (2*Real.pi*t))).congr (ae_of_all _ fun y => ?_)
  change (a⁻¹ * Real.sqrt (2*Real.pi*t)) * (heatKernel t (x-y) * fieldValue w y) =
    gaussianTest b a x y * fieldValue w y
  have he : -(x-y)^2/(2*t) = -b*(y-x)^2/a := by
    dsimp [t]
    field_simp
    ring
  rw [gaussianTest, heatKernel, if_pos ht, he]
  have h : Real.sqrt (2*Real.pi*t) ≠ 0 := by positivity
  field_simp

theorem integral_gaussianTest_field (b a : ℝ) (w : WeightedProfile) (x : ℝ) :
    (∫ y, gaussianTest b a x y * fieldValue w y) = gaussianAverage b a w x := by
  simp only [gaussianTest, gaussianAverage, mul_assoc, integral_const_mul]

theorem integral_prefixTest_field {b : ℝ} (hb : 0 < b) (k : ℕ) (w : WeightedProfile) (x : ℝ) :
    (∫ y, prefixTest b k x y * fieldValue w y) =
      ∑ j ∈ range (k+1), gaussianAverage b (dyadicRadius j) w x := by
  simp only [prefixTest, sum_mul]
  rw [integral_finset_sum _ (fun j _ => gaussianTest_field_integrable hb (dyadic_pos j) w x)]
  simp only [integral_gaussianTest_field]

end SBM.SelectionScreenInitialEnvelope
