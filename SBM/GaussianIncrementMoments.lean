import SBM.WhiteNoiseCoordinateContinuity
import Mathlib.Probability.HasLaw

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}

/-- Gaussian increments have the full range of finite moments. -/
theorem memLp_of_gaussian_increment (hX : HasLaw X (gaussianReal 0 v) P)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp X p P := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := v) p hp
  rw [← hX.map_eq] at h
  simpa only [Function.id_comp] using (memLp_map_measure_iff h.1 hX.aemeasurable).1 h

theorem integral_sq_of_gaussian_increment (hX : HasLaw X (gaussianReal 0 v) P) :
    (∫ ω, X ω ^ 2 ∂P) = (v : ℝ) := by
  have h := hX.variance_eq
  rw [variance_eq_integral hX.aemeasurable, variance_id_gaussianReal, hX.integral_eq,
    integral_id_gaussianReal] at h
  simpa only [sub_zero] using h

theorem integral_fourth_of_gaussian_increment (hX : HasLaw X (gaussianReal 0 v) P) :
    (∫ ω, X ω ^ 4 ∂P) = 3 * (v : ℝ) ^ 2 := by
  rw [show (fun ω => X ω ^ 4) = (fun x : ℝ => x ^ 4) ∘ X from rfl,
    hX.integral_comp (by fun_prop), integral_gaussian_fourth_centered]

theorem memLp_sq_of_gaussian_increment (hX : HasLaw X (gaussianReal 0 v) P) :
    MemLp (fun ω => X ω ^ 2) 2 P := by
  apply (memLp_two_iff_integrable_sq (hX.aemeasurable.pow_const 2).aestronglyMeasurable).2
  apply ((memLp_of_gaussian_increment hX 4 (by simp)).integrable_norm_pow (p := 4) (by decide)).congr
  exact Filter.Eventually.of_forall fun ω => by
    change ‖X ω‖ ^ 4 = (X ω ^ 2) ^ 2
    rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs]

/-- The integrated absolute third moment has Brownian scaling. -/
theorem integral_abs_cube_of_gaussian_increment_le (hX : HasLaw X (gaussianReal 0 v) P) :
    (∫ ω, |X ω| ^ 3 ∂P) ≤ Real.sqrt 3 * (v : ℝ) * Real.sqrt v := by
  have h2 := memLp_of_gaussian_increment hX 2 (by simp)
  have hsq := memLp_sq_of_gaussian_increment hX
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (μ := P) (f := fun ω => X ω ^ 2) (g := fun ω => |X ω|)
    (ae_of_all _ (fun _ => sq_nonneg _)) (ae_of_all _ (fun _ => abs_nonneg _))
    (by simpa using hsq) (by simpa [Real.norm_eq_abs] using h2.norm)
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two, sq_abs, ← pow_mul,
    show 2 * 2 = (4 : ℕ) by decide, integral_fourth_of_gaussian_increment hX,
    integral_sq_of_gaussian_increment hX] at h
  calc
    _ = ∫ ω, X ω ^ 2 * |X ω| ∂P := by
      congr with ω
      rw [pow_succ, sq_abs]
    _ ≤ _ := h
    _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (show 0 ≤ (v : ℝ) from v.property)]

end SBM
