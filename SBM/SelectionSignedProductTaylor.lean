import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

namespace SBM.SelectionSignedProductTaylor

/-- The compensated second-order increment for the signed exponential product.
The bracket increments are `a` and `c`, while `m` and `n` are the martingale increments. -/
noncomputable def innovation (x y m n a c : ℝ) : ℝ :=
  Real.exp (-x) * (n - y*m + y*(m^2-a)/2 - (m*n-c))

private theorem exp_neg_taylor (u : ℝ) :
    |Real.exp (-u) - (1-u+u^2/2)| ≤ |u|^3*Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-u : ℝ) : ℂ) 3
  have he : (∑ j ∈ Finset.range 3, (((-u : ℝ) : ℂ)^j / j.factorial)) =
      ((1-u+u^2/2 : ℝ) : ℂ) := by
    norm_num [Finset.sum_range_succ]
    ring
  rw [he,← Complex.ofReal_exp,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real] at h
  simpa only [Real.norm_eq_abs,abs_neg] using h

/-- One localized Taylor step. The two drift terms are absorbed into
the centered square and cross terms of `innovation`. -/
theorem abs_product_increment_sub_innovation_le
    {x y u v m n a c K δ : ℝ}
    (hu : u = m+a/2) (hv : v = n+c)
    (hx : |x| ≤ K) (hy : |y| ≤ K) (hy' : |y+v| ≤ K)
    (hmu : |u| ≤ δ) (hmv : |v| ≤ δ) (hm : |m| ≤ δ) :
    |Real.exp (-(x+u))*(y+v) - Real.exp (-x)*y - innovation x y m n a c| ≤
      Real.exp K * δ * ((K*Real.exp δ+1)*u^2+(K+1)*|a|+|c|) := by
  have hδ₀ : 0 ≤ δ := (abs_nonneg u).trans hmu
  have hK : 0 ≤ K := (abs_nonneg x).trans hx
  let e := Real.exp (-u)-(1-u+u^2/2)
  have he : |e| ≤ (δ*u^2)*Real.exp δ := by
    refine (exp_neg_taylor u).trans ?_
    rw [pow_succ, sq_abs]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hmu (sq_nonneg _)).trans_eq (mul_comm _ _))
      (Real.exp_le_exp.mpr hmu) (Real.exp_pos _).le (by positivity)
  have hEq :
      Real.exp (-(x+u))*(y+v) - Real.exp (-x)*y - innovation x y m n a c =
      Real.exp (-x)*((y+v)*e + v*u^2/2 +
        (y*(a/2)*(u+m)/2 - (a/2)*v - m*c)) := by
    rw [neg_add, Real.exp_add]
    unfold innovation e
    linear_combination (Real.exp (-x)*(y*(u+m)/2-v-y))*hu +
      (Real.exp (-x)*(1-m))*hv
  have hpa : |(y+v)*e| ≤ K*((δ*u^2)*Real.exp δ) := by
    rw [abs_mul]
    exact mul_le_mul hy' he (abs_nonneg _) hK
  have hpv : |v*u^2/2| ≤ δ*u^2/2 := by
    rw [abs_div, abs_mul v (u^2), abs_of_nonneg (sq_nonneg u),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmv (sq_nonneg _)) (by norm_num)
  have huu : |u+m| ≤ 2*δ := (abs_add_le _ _).trans (by linarith)
  have hqa : |y*(a/2)*(u+m)/2| ≤ K*|a| *δ/2 := by
    simp only [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := mul_le_mul (mul_le_mul_of_nonneg_right hy
      (show 0 ≤ |a| / 2 by positivity)) huu (abs_nonneg (u+m))
      (mul_nonneg hK (show 0 ≤ |a| / 2 by positivity))
    have hh := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [hh]
  have hqv : |a/2*v| ≤ |a| *δ/2 := by
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hmv (by positivity)).trans_eq (by ring)
  have hqc : |m*c| ≤ δ*|c| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  rw [hEq, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have hsum := (abs_add_le ((y+v)*e+v*u^2/2) _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hpa hpv))
      ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hqa hqv)) hqc)))
  have hsum' : K*((δ*u^2)*Real.exp δ) + δ*u^2/2 + (K*|a| *δ/2 + |a| *δ/2 + δ*|c|) ≤
      δ*((K*Real.exp δ+1)*u^2+(K+1)*|a|+|c|) := by
    have h := mul_nonneg hδ₀ (sq_nonneg u)
    have h' := mul_nonneg hδ₀ (abs_nonneg a)
    have h'' := mul_nonneg hK h'
    nlinarith only [h,h',h'']
  have hex : Real.exp (-x) ≤ Real.exp K := Real.exp_le_exp.mpr ((neg_le_abs x).trans hx)
  rw [mul_assoc (Real.exp K) δ]
  exact mul_le_mul hex (hsum.trans hsum') (abs_nonneg _) (Real.exp_pos _).le

end SBM.SelectionSignedProductTaylor
