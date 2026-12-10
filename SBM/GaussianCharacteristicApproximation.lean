import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp

open Complex Finset

namespace SBM

/-- The second-order Taylor remainder on the imaginary axis is
globally bounded by a constant times the cube of the argument. -/
theorem norm_characteristic_taylor_remainder_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * I) - (1 + (x : ℂ) * I + ((x : ℂ) * I) ^ 2 / 2)‖ ≤
      4 * |x| ^ 3 := by
  let z : ℂ := (x : ℂ) * I
  have hzn : ‖z‖ = |x| := by simp [z, Real.norm_eq_abs]
  have hze : ‖Complex.exp z‖ = 1 := Complex.norm_exp_ofReal_mul_I x
  change ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ _
  by_cases h : ‖z‖ ≤ 1
  · have hbound := Complex.exp_bound (x := z) (n := 3) h (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hbound
    have hc : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 * (2 / 9) := by
      simpa using hbound
    rw [← hzn]
    exact hc.trans (by nlinarith [pow_nonneg (norm_nonneg z) 3])
  · have h₀ : 1 ≤ ‖z‖ := (lt_of_not_ge h).le
    have h₁ : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (norm_nonneg z)]
    have h₂ : ‖z‖ ^ 2 ≤ ‖z‖ ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (sq_nonneg ‖z‖)]
    rw [← hzn]
    calc
      _ ≤ ‖Complex.exp z‖ + (‖1 + z‖ + ‖z ^ 2 / 2‖) :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ 1 + ((1 + ‖z‖) + ‖z‖ ^ 2 / 2) := by
        rw [hze, norm_div, norm_pow, Complex.norm_two]
        exact add_le_add_left (add_le_add_right (by simpa using norm_add_le (1 : ℂ) z) _) _
      _ ≤ _ := by linarith

/-- A contraction recurrence accumulates at most the sum of its
local errors. -/
theorem norm_iterated_characteristic_error_le (r : ℂ) (hr : ‖r‖ ≤ 1)
    (f : ℕ → ℂ) (ε : ℝ) (N : ℕ)
    (hstep : ∀ i < N, ‖f (i + 1) - r * f i‖ ≤ ε) :
    ‖f N - r ^ N * f 0‖ ≤ N * ε := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hStep := hstep n (Nat.lt_succ_self n)
    have hPrev := ih (fun i hi => hstep i (hi.trans (Nat.lt_succ_self n)))
    have hcalc : f (n + 1) - r ^ (n + 1) * f 0 =
        (f (n + 1) - r * f n) + r * (f n - r ^ n * f 0) := by
      rw [pow_succ']
      ring
    calc
      _ ≤ ‖f (n + 1) - r * f n‖ + ‖r‖ * ‖f n - r ^ n * f 0‖ := by
        rw [hcalc, ← norm_mul]
        exact norm_add_le _ _
      _ ≤ ε + 1 * (n * ε) :=
        add_le_add hStep (mul_le_mul hr hPrev (norm_nonneg _) (by norm_num))
      _ = _ := by push_cast; ring

/-- A nonnegative Gaussian exponent can be replaced by its linear
term with a quadratic error uniformly in the step size. -/
theorem norm_exp_neg_real_sub_linear_le {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (-(x : ℂ)) - (1 - (x : ℂ))‖ ≤ x ^ 2 := by
  by_cases h : x ≤ 1
  · have hsmall : ‖-(x : ℂ)‖ ≤ 1 := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, h]
    have hh := Complex.norm_exp_sub_one_sub_id_le hsmall
    convert hh using 1
    · ring_nf
    · simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  · have hl : 1 ≤ x := (lt_of_not_ge h).le
    have hbound : ‖Complex.exp (-(x : ℂ))‖ ≤ 1 := by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    have hn : ‖1 - (x : ℂ)‖ = x - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hl), neg_sub]
    refine (norm_sub_le _ _).trans ((add_le_add hbound hn.le).trans ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hx]

end SBM
