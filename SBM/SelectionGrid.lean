import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace SBM.SelectionPacking

/-- The finite scalar sum used in the two-time proposal estimate. The indices
in the sum represent the positive integer lags from one through `N`. -/
theorem sum_lag_rpow_le (N : ℕ) {ell : ℝ} (h₀ : 0 ≤ ell) (h₁ : ell < 1) :
    (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-ell)) ≤
      (N : ℝ) ^ (1 - ell) / (1 - ell) := by
  have hden : 0 < 1 - ell := sub_pos.mpr h₁
  cases N with
  | zero => simp [Real.zero_rpow hden.ne']
  | succ n =>
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-ell)) (Set.Icc 1 (1 + (n : ℝ))) := by
      intro a ha b _ hab
      exact Real.rpow_le_rpow_of_exponent_nonpos (zero_lt_one.trans_le ha.1) hab (neg_nonpos.mpr h₀)
    have hint := hanti.sum_le_integral
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -ell)), Real.one_rpow,
      show -ell + 1 = 1 - ell by ring] at hint
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow]
    calc
      _ ≤ (((1 : ℝ) + n) ^ (1 - ell) - 1) / (1 - ell) + 1 := by
        simpa [Nat.cast_add, one_add_one_eq_two, add_comm, add_left_comm, add_assoc] using add_le_add_right hint 1
      _ ≤ ((1 : ℝ) + n) ^ (1 - ell) / (1 - ell) := by
        have hone : (1 : ℝ) ≤ 1 / (1 - ell) := (le_div_iff₀ hden).mpr (by linarith)
        rw [sub_div]
        linarith
      _ = _ := by rw [Nat.cast_succ, add_comm (1 : ℝ)]

/-- The scalar estimate at the script's spacing `4 * m`. -/
theorem sum_grid_lag_rpow_le (N : ℕ) {ell m : ℝ}
    (h₀ : 0 ≤ ell) (h₁ : ell < 1) (hm : 0 < m) :
    (∑ k ∈ Finset.range N, m * (4 * ((k + 1 : ℕ) : ℝ) * m) ^ (-ell)) ≤
      (4 * m * (N : ℝ)) ^ (1 - ell) / (4 * (1 - ell)) := by
  have hstep : 0 < 4 * m := by positivity
  have hden : 0 < 1 - ell := sub_pos.mpr h₁
  have hcoef : 0 ≤ m * (4 * m) ^ (-ell) :=
    mul_nonneg hm.le (Real.rpow_nonneg hstep.le _)
  calc
    _ = (m * (4 * m) ^ (-ell)) * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-ell) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [show 4 * ((k + 1 : ℕ) : ℝ) * m = (4 * m) * ((k + 1 : ℕ) : ℝ) by ring,
        Real.mul_rpow hstep.le (Nat.cast_nonneg _), mul_assoc]
    _ ≤ (m * (4 * m) ^ (-ell)) * ((N : ℝ) ^ (1 - ell) / (1 - ell)) :=
      mul_le_mul_of_nonneg_left (sum_lag_rpow_le N h₀ h₁) hcoef
    _ = _ := by
      rw [Real.mul_rpow hstep.le (Nat.cast_nonneg _),
        show 1 - ell = -ell + 1 by ring,
        Real.rpow_add_one hstep.ne' (-ell)]
      rw [show -ell + 1 = 1 - ell by ring]
      field_simp

end SBM.SelectionPacking
