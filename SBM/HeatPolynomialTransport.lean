import SBM.HeatFlowInitialDerivative
import SBM.GaussianPolynomialMoments

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SBM

/-- The heat-flow integral may use an unscaled Gaussian of variance
equal to the lag, including the zero-lag Dirac law. -/
theorem heatFlow_eq_centeredGaussian (f : ℝ → ℝ) (hf : Measurable f) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatFlow f t x = ∫ z, f (x + z) ∂gaussianReal 0 t.toNNReal := by
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    simp [heatFlow, gaussianReal_zero_var]
  · let a := Real.sqrt t
    have hVar : (⟨a ^ 2, sq_nonneg a⟩ : ℝ≥0) = t.toNNReal := by
      apply Subtype.ext
      exact (Real.sq_sqrt ht).trans (Real.coe_toNNReal _ ht).symm
    rw [heatFlow_eq_standardGaussian f h x]
    have hm := gaussianReal_map_const_mul (μ := 0) (v := 1) a
    rw [mul_zero, mul_one, hVar] at hm
    rw [← hm]
    have hmap : Measurable (fun z : ℝ => a * z) := by fun_prop
    have hf' : Measurable (fun z : ℝ => f (x + z)) := by fun_prop
    rw [integral_map hmap.aemeasurable hf'.aestronglyMeasurable]
    simp only [pointSourceStandardGaussian, a, add_comm x]

/-- The second moment is transported by adding the heat lag. -/
theorem heatFlow_centered_sq (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatFlow (fun y => (y - c) ^ 2) t x = (x - c) ^ 2 + t := by
  rw [heatFlow_eq_centeredGaussian _ (by fun_prop) ht x]
  simp_rw [show ∀ z : ℝ, x + z - c = (x - c) + z from fun _ => by ring]
  rw [integral_gaussianReal_shift_pow]
  norm_num [Finset.sum_range_succ, centeredGaussianMoment, Nat.choose, Real.coe_toNNReal _ ht]
  ring

/-- The exact fourth moment after the same heat step. -/
theorem heatFlow_centered_fourth (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatFlow (fun y => (y - c) ^ 4) t x = (x - c) ^ 4 + 6 * (x - c) ^ 2 * t + 3 * t ^ 2 := by
  rw [heatFlow_eq_centeredGaussian _ (by fun_prop) ht x]
  simp_rw [show ∀ z : ℝ, x + z - c = (x - c) + z from fun _ => by ring]
  rw [integral_gaussianReal_shift_pow]
  norm_num [Finset.sum_range_succ, centeredGaussianMoment, Nat.choose, Real.coe_toNNReal _ ht]
  ring

end SBM
