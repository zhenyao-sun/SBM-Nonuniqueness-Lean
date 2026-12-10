import SBM.GaussianCharacteristicStep
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt

open Complex Set Filter
open scoped Topology

namespace SBM

/-- An approximate exponential recurrence along all deterministic
partitions gives the exact exponential endpoint identity. -/
theorem eq_exponential_of_local_characteristic_error {s t : ℝ} (hst : s ≤ t)
    (f : ℝ → ℂ) {q : ℝ} (hq : 0 ≤ q) (C D : ℝ)
    (hstep : ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, a ≤ b →
      ‖f b - Complex.exp (-(q * (b - a) : ℝ)) * f a‖ ≤
        C * (b - a) * Real.sqrt (b - a) + D * (b - a) ^ 2) :
    f t = Complex.exp (-(q * (t - s) : ℝ)) * f s := by
  let d (n : ℕ) := (t - s) / ((n : ℝ) + 1)
  have hdn (n : ℕ) : 0 ≤ d n := div_nonneg (sub_nonneg.mpr hst) (by positivity)
  have hdelta : Tendsto d atTop (𝓝 0) := by
    have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hcast
    simpa [d, div_eq_mul_inv] using h.const_mul (t - s)
  let E (n : ℕ) : ℝ := C * (t - s) * Real.sqrt (d n) + D * (t - s) * d n
  have hE : Tendsto E atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hdelta
    simpa only [E, Function.comp_apply, Real.sqrt_zero, mul_zero, add_zero] using
      (hsqrt.const_mul (C * (t - s))).add (hdelta.const_mul (D * (t - s)))
  have hb (n : ℕ) :
      ‖f t - Complex.exp (-(q * (t - s) : ℝ)) * f s‖ ≤ E n := by
    let N := n + 1
    let clock (i : ℕ) := s + (i : ℝ) * d n
    let r : ℂ := Complex.exp (-(q * d n : ℝ))
    let ε := C * d n * Real.sqrt (d n) + D * (d n) ^ 2
    have hdN : (N : ℝ) * d n = t - s := by
      have hN : (N : ℝ) ≠ 0 := by unfold N; positivity
      change (N : ℝ) * ((t - s) / ((n : ℝ) + 1)) = _
      rw [show (n : ℝ) + 1 = (N : ℝ) from by simp [N], mul_div_cancel₀ _ hN]
    have hr : ‖r‖ ≤ 1 := by
      change ‖Complex.exp (-(q * d n : ℝ) : ℂ)‖ ≤ 1
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq (hdn n)))
    have hclock (i : ℕ) (hi : i ≤ N) : clock i ∈ Icc s t := by
      refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hdn n)), ?_⟩
      change s + (i : ℝ) * d n ≤ t
      have hmul := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ N by exact_mod_cast hi) (hdn n)
      rw [hdN] at hmul
      linarith
    have hlocal (i : ℕ) (hi : i < N) : ‖f (clock (i + 1)) - r * f (clock i)‖ ≤ ε := by
      have heq : clock (i + 1) - clock i = d n := by
        simp only [clock, Nat.cast_succ]
        ring
      have hh := hstep (clock i) (hclock i hi.le) (clock (i + 1)) (hclock _ (Nat.succ_le_of_lt hi))
        (sub_nonneg.mp (heq.symm ▸ hdn n))
      simpa only [heq, r, ε] using hh
    have hmain := norm_iterated_characteristic_error_le r hr (fun i => f (clock i)) ε N hlocal
    have hzero : clock 0 = s := by simp [clock]
    have hlast : clock N = t := by simp [clock, hdN]
    have hrp : r ^ N = Complex.exp (-(q * (t - s) : ℝ)) := by
      change Complex.exp (-(q * d n : ℝ) : ℂ) ^ N = _
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      have hh := congrArg (fun z : ℝ => (z : ℂ)) hdN
      push_cast at hh
      linear_combination -(q : ℂ) * hh
    have hsum : (N : ℝ) * ε = E n := by
      change (N : ℝ) * (C * d n * Real.sqrt (d n) + D * (d n) ^ 2) = _
      unfold E
      linear_combination (C * Real.sqrt (d n) + D * d n) * hdN
    simpa only [hzero, hlast, hrp, hsum] using hmain
  have hbound : ‖f t - Complex.exp (-(q * (t - s) : ℝ)) * f s‖ ≤ 0 :=
    ge_of_tendsto' hE hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)

end SBM
