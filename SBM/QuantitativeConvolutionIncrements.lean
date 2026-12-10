import SBM.ConvolutionSpatialBound
import SBM.HeatKernelIncrementEnergy
import SBM.PointSourceApproximation

open MeasureTheory Set

namespace SBM

/-- The joint squared kernel increment has the space and time powers
needed to obtain the archived one-half and one-quarter exponents. -/
theorem integral_sq_sub_convolutionKernel_joint_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x y : ℝ) :
    (∫ p, (convolutionKernel t x p - convolutionKernel s y p) ^ 2 ∂intensity) ≤
      8 * (Real.sqrt Real.pi)⁻¹ * (|x - y| + Real.sqrt (t - s)) := by
  have ht := hs.trans hst
  let A (p : SpaceTime) := (convolutionKernel t x p - convolutionKernel t y p) ^ 2
  let B (p : SpaceTime) := (convolutionKernel t y p - convolutionKernel s y p) ^ 2
  have hA : Integrable A intensity := integrable_sq_sub_convolutionKernel ht ht x y
  have hB : Integrable B intensity := integrable_sq_sub_convolutionKernel hs ht y y
  have h := integral_mono (integrable_sq_sub_convolutionKernel hs ht x y)
    ((hA.add hB).const_mul 2) (fun p => by
      simp only [Pi.add_apply, A, B]
      nlinarith [sq_nonneg ((convolutionKernel t x p - convolutionKernel t y p) -
        (convolutionKernel t y p - convolutionKernel s y p))])
  change (∫ p, (convolutionKernel t x p - convolutionKernel s y p) ^ 2 ∂intensity) ≤
    ∫ p, 2 * (A p + B p) ∂intensity at h
  rw [integral_const_mul, integral_add hA hB] at h
  have h₁ : (∫ p, A p ∂intensity) ≤ 4 * (Real.sqrt Real.pi)⁻¹ * |x - y| := by
    refine (integral_sq_sub_convolutionKernel_space_le ht x y).trans ?_
    rw [div_eq_mul_inv]
    nlinarith [mul_nonneg (abs_nonneg (x - y)) (inv_nonneg.mpr (Real.sqrt_nonneg Real.pi))]
  have h₂ := integral_sq_sub_convolutionKernel_time_le hs hst y
  have hsqrt : Real.sqrt ((t - s) / 2) ≤ Real.sqrt (t - s) :=
    Real.sqrt_le_sqrt (by linarith)
  refine h.trans ?_
  change 2 * ((∫ p, A p ∂intensity) + ∫ p, B p ∂intensity) ≤ _
  calc
    _ ≤ 2 * (4 * (Real.sqrt Real.pi)⁻¹ * |x - y| +
        (2 * Real.sqrt ((t - s) / 2)) / Real.sqrt Real.pi) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)
    _ ≤ 2 * (4 * (Real.sqrt Real.pi)⁻¹ * |x - y| +
        (2 * Real.sqrt (t - s)) / Real.sqrt Real.pi) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) (Real.sqrt_nonneg _)) _) (by norm_num)
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (t - s)) (inv_nonneg.mpr (Real.sqrt_nonneg Real.pi))]

end SBM
