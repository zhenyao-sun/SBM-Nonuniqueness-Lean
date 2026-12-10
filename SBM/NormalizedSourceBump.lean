import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped ContDiff NNReal

namespace SBM

/-- A fixed smooth nonnegative source bump with support radius two,
unit square integral and finite global Lipschitz and supremum bounds. -/
theorem exists_normalized_smoothSourceBump :
    ∃ (w : ℝ → ℝ) (L : ℝ≥0) (B : ℝ),
      ContDiff ℝ ∞ w ∧ LipschitzWith L w ∧ 0 ≤ B ∧
      (∀ x, 0 ≤ w x) ∧ (∀ x, |w x| ≤ B) ∧ (∀ x, 2 < |x| → w x = 0) ∧
      (∫ x, w x ^ 2) = 1 ∧ Integrable w ∧ (∀ x ∈ Icc (-1 : ℝ) 1, 0 < w x) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g (x : ℝ) := b x ^ 2
  have hg : HasCompactSupport g := by
    simpa only [g, pow_two, Pi.mul_apply] using b.hasCompactSupport.mul_left (f := (b : ℝ → ℝ))
  have hb₀ : b 0 = 1 := b.one_of_mem_closedBall (by simp [b, Metric.mem_closedBall])
  have hg₀ : g 0 ≠ 0 := by simp [g, hb₀]
  have hbDiff : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  let I := ∫ x, g x
  have hI : 0 < I := (hbDiff.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := volume) hg (fun x => sq_nonneg (b x)) hg₀
  let c := (Real.sqrt I)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg I)
  let w (x : ℝ) := c * b x
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul hbDiff
  have hws : HasCompactSupport w := b.hasCompactSupport.mul_left (f := fun _ => c)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hws hw (by simp)
  have hw₀ (x : ℝ) : 0 ≤ w x := mul_nonneg hc (b.nonneg' x)
  refine ⟨w, L, c, hw, hL, hc, hw₀, ?_, ?_, ?_, hw.continuous.integrable_of_hasCompactSupport hws, ?_⟩
  · intro x
    rw [abs_of_nonneg (hw₀ x)]
    exact mul_le_of_le_one_right hc b.le_one
  · intro x hx
    have h := b.zero_of_le_dist (x := x) (by simpa [b, Real.dist_eq] using hx.le)
    simp only [w, h, mul_zero]
  · have hsq : c ^ 2 = I⁻¹ := by rw [show c = (Real.sqrt I)⁻¹ from rfl, inv_pow, Real.sq_sqrt hI.le]
    simp only [w, mul_pow, integral_const_mul, hsq]
    exact inv_mul_cancel₀ hI.ne'

  · intro x hx
    have hb : b x = 1 := b.one_of_mem_closedBall (by
      simpa [b, Metric.mem_closedBall, Real.dist_eq, abs_le] using hx)
    simpa only [w, hb, mul_one] using (inv_pos.mpr (Real.sqrt_pos.mpr hI))

end SBM
