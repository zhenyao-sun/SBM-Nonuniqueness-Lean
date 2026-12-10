import SBM.PointSourceNonstationarySpectralComparison

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

/-- The finite point-source profile converges to the actual infinite
profile at the archived spectral rate with an arbitrarily small loss.
This statement keeps the positive starting time and growth constant
outside the quantifier over strengths. -/
theorem pointSourceProfile_timeOne_spectral_rate {F : ℝ → ℝ} (hF : Continuous F)
    {B C d ell : ℝ} (hFB : ∀ x, F x ∈ Icc 0 B) (hd : 1 / 4 < d)
    (hbar : ∀ x, 0 ≤ F x ∧ F x ≤ pointSourceGaussianBarrier C d 1 x)
    (hconv : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e)
    (hNorm : ∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ)))
    {e : ℝ} (he : 0 < e) (heB : e ≤ B) :
    ∃ s₀ ≥ (1 : ℝ), ∃ M ≥ (0 : ℝ), ∀ s ≥ s₀, ∀ {u : ℝ × ℝ → ℝ},
      IsPointSourceLimit (Real.sqrt s) 0 u → ∀ x,
        F x - u (1, x) ∈ Icc 0 (M * s ^ (1 / 2 - ell + e)) := by
  obtain ⟨N, hN⟩ := pointSource_difference_scaled_killing_bounds hconv he
  obtain ⟨v, hv⟩ := exists_isPointSourceLimit (q := 1) zero_le_one 0
  let a : ℝ := ((N : ℝ) + 1) ^ 2
  have ha₁ : 1 ≤ a := by
    dsimp [a]
    have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have ha : 0 < a := zero_lt_one.trans_le ha₁
  have haN : (N : ℝ) ≤ Real.sqrt a := by
    dsimp [a]
    rw [Real.sqrt_sq (by positivity)]
    linarith
  let l := Real.log a
  let W := fun p => infinitePointSource F p - v p
  let f := logarithmicHeatProfile W a
  have hf : MemLp f 2 pointSourceStandardGaussian :=
    memLp_pointSource_difference_relative hF hd hbar hconv zero_le_one hv ha
  let M := heatKernel (1 / 2) 0 * Real.exp ((e - ell) * (-Real.log 2 - l)) * ‖hf.toLp f‖
  refine ⟨4 * a, by linarith, M, by dsimp [M]; exact mul_nonneg (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le) (norm_nonneg _), fun s hs u hu x => ?_⟩
  have hs₀ : 0 < s := by linarith
  have hsa : a < s / 2 := by linarith
  have hh : 0 < s / 2 := by positivity
  let T := Real.log (s / 2) - l
  have hT : 0 < T := sub_pos.mpr (Real.log_lt_log ha hsa)
  have hel : Real.exp l = a := Real.exp_log ha
  have helt : Real.exp (l + T) = s / 2 := by
    rw [show l + T = Real.log (s / 2) by dsimp [T]; ring, Real.exp_log hh]
  have hb (r : ℝ) (hr : r ∈ Ioo 0 T) (y : ℝ) :
      F y - e ≤ (Real.exp (l + r) *
        (infinitePointSource F (Real.exp (l + r), Real.sqrt (Real.exp (l + r)) * y) +
          v (Real.exp (l + r), Real.sqrt (Real.exp (l + r)) * y))) / 2 := by
    have hge : a ≤ Real.exp (l + r) := by
      rw [← hel]
      exact Real.exp_le_exp.mpr (by linarith [hr.1])
    have hn : (N : ℝ) ≤ 1 * Real.sqrt (Real.exp (l + r)) := by
      rw [one_mul]
      exact haN.trans (Real.sqrt_le_sqrt hge)
    have h := (hN zero_le_one hv (Real.exp_pos _) hn y).1
    rw [← mul_div_assoc] at h
    exact h
  obtain ⟨hf', hg, hnorm⟩ := pointSource_difference_relative_norm_decay hF hFB hd hbar hconv
    hNorm zero_le_one hv hT he.le heB hb
  obtain ⟨hw, hstep⟩ := pointSource_timeOneError_le_relativeHalfTime hF hFB hd hbar hconv hv hs₀ hu
  have hn : ‖hw.toLp (logarithmicHeatProfile W (s / 2))‖ ≤
      Real.exp ((e - ell) * T) * ‖hf.toLp f‖ := by
    simpa only [hel, helt, f, W] using hnorm
  have hkernel : s * heatKernel (s / 2) 0 = Real.sqrt s * heatKernel (1 / 2) 0 := by
    have h := heatKernel_sq_scale (a := Real.sqrt s) (t := 1 / 2)
      (Real.sqrt_pos.mpr hs₀) (by norm_num) 0
    rw [Real.sq_sqrt hs₀.le, mul_zero, show (1 / 2 : ℝ) * s = s / 2 by ring] at h
    rw [h, ← mul_assoc, ← pow_two, Real.sq_sqrt hs₀.le]
  have heq : (s * heatKernel (s / 2) 0) *
      (Real.exp ((e - ell) * T) * ‖hf.toLp f‖) = M * s ^ (1 / 2 - ell + e) := by
    rw [hkernel, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs₀, Real.rpow_def_of_pos hs₀]
    have htlog : T = Real.log s + (-Real.log 2 - l) := by
      dsimp [T]
      rw [Real.log_div hs₀.ne' (by norm_num)]
      ring
    have hex : Real.exp ((e - ell) * T) =
        Real.exp ((e - ell) * Real.log s) * Real.exp ((e - ell) * (-Real.log 2 - l)) := by
      rw [htlog, mul_add, Real.exp_add]
    rw [hex]
    dsimp [M]
    rw [show Real.log s * (1 / 2 - ell + e) = Real.log s * (1 / 2) + (e - ell) * Real.log s by ring,
      Real.exp_add]
    ring
  refine ⟨(hstep x).1, (hstep x).2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hn (mul_nonneg hs₀.le (heatKernel_nonneg _ _))).trans_eq heq

end SBM
