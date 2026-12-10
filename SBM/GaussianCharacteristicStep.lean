import SBM.GaussianCharacteristicApproximation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Complex

namespace SBM

/-- The complex character with real frequency `u`. -/
noncomputable def gaussianPhase (u x : ℝ) : ℂ := Complex.exp (((u * x : ℝ) : ℂ) * I)

theorem norm_gaussianPhase (u x : ℝ) : ‖gaussianPhase u x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem gaussianPhase_add (u x y : ℝ) :
    gaussianPhase u (x + y) = gaussianPhase u x * gaussianPhase u y := by
  simp [gaussianPhase, mul_add, add_mul, Complex.exp_add]

/-- The integrated one-step characteristic-function error follows
from the first, second, and third increment estimates tested against
a bounded past observable. -/
theorem norm_integral_gaussianPhase_step_le
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {H : Ω → ℂ} {Z : Ω → ℝ} (hH : Measurable H) (hH₁ : ∀ ω, ‖H ω‖ ≤ 1)
    (hZ : Measurable Z) (hZi : Integrable Z μ)
    (hZ2 : Integrable (fun ω => Z ω ^ 2) μ)
    (hZ3 : Integrable (fun ω => |Z ω| ^ 3) μ)
    (u v : ℝ) {C₂ C₃ : ℝ}
    (h₁ : (∫ ω, H ω * (Z ω : ℂ) ∂μ) = 0)
    (h₂ : ‖∫ ω, H ω * ((Z ω ^ 2 - v : ℝ) : ℂ) ∂μ‖ ≤ C₂)
    (h₃ : (∫ ω, |Z ω| ^ 3 ∂μ) ≤ C₃) :
    ‖(∫ ω, H ω * gaussianPhase u (Z ω) ∂μ) -
      (1 - (u : ℂ) ^ 2 * v / 2) * (∫ ω, H ω ∂μ)‖ ≤
      4 * |u| ^ 3 * C₃ + u ^ 2 / 2 * C₂ := by
  let q : ℂ := (u : ℂ) * I
  let c : ℂ := (u : ℂ) ^ 2 / 2
  let A (ω : Ω) : ℂ := H ω * (Z ω : ℂ)
  let B (ω : Ω) : ℂ := H ω * ((Z ω ^ 2 - v : ℝ) : ℂ)
  let R (ω : Ω) : ℂ := H ω * (gaussianPhase u (Z ω) -
    (1 + (((u * Z ω : ℝ) : ℂ) * I) + (((u * Z ω : ℝ) : ℂ) * I) ^ 2 / 2))
  have hP : Measurable (fun ω => gaussianPhase u (Z ω)) := by
    unfold gaussianPhase
    fun_prop
  have hA : Integrable A μ := by
    apply hZi.norm.mono' (hH.mul hZ.complex_ofReal).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      simp only [norm_mul, Complex.norm_real]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hH₁ ω) (norm_nonneg (Z ω))
  have hB : Integrable B μ := by
    have hi := hZ2.sub (integrable_const v)
    have hm := (hZ.pow_const 2).sub_const v
    apply hi.norm.mono' (hH.mul hm.complex_ofReal).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      simp only [norm_mul, Complex.norm_real]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hH₁ ω) (norm_nonneg (Z ω ^ 2 - v))
  let C (ω : Ω) := 4 * |u| ^ 3 * |Z ω| ^ 3
  have hRnorm (ω : Ω) : ‖R ω‖ ≤ C ω := by
    rw [show ‖R ω‖ = ‖H ω‖ * ‖gaussianPhase u (Z ω) -
      (1 + (((u * Z ω : ℝ) : ℂ) * I) + (((u * Z ω : ℝ) : ℂ) * I) ^ 2 / 2)‖ from norm_mul _ _]
    refine (mul_le_mul_of_nonneg_right (hH₁ ω) (norm_nonneg _)).trans ?_
    rw [one_mul]
    exact (norm_characteristic_taylor_remainder_le (u * Z ω)).trans_eq (by
      simp only [C, abs_mul, mul_pow, mul_assoc])
  have hR : Integrable R μ := by
    apply (hZ3.const_mul (4 * |u| ^ 3)).mono' ?_ (ae_of_all _ hRnorm)
    unfold R
    exact (hH.mul (hP.sub (by fun_prop))).aestronglyMeasurable
  have hHi : Integrable H μ :=
    (integrable_const (1 : ℝ)).mono' hH.aestronglyMeasurable (ae_of_all _ hH₁)
  have hHP : Integrable (fun ω => H ω * gaussianPhase u (Z ω)) μ := by
    apply hHi.norm.mono' (hH.mul hP).aestronglyMeasurable
    exact ae_of_all _ fun ω => by rw [norm_mul, norm_gaussianPhase, mul_one]
  have heq (ω : Ω) : H ω * gaussianPhase u (Z ω) - (1 - (u : ℂ) ^ 2 * v / 2) * H ω =
      R ω + q * A ω - c * B ω := by
    simp only [R, A, B, q, c, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
    have hsq : ((u : ℂ) * (Z ω : ℂ) * I) ^ 2 = -((u : ℂ) ^ 2 * (Z ω : ℂ) ^ 2) := by
      rw [mul_pow, mul_pow, Complex.I_sq, mul_neg_one]
    rw [hsq]
    ring
  have hrepr : (∫ ω, H ω * gaussianPhase u (Z ω) ∂μ) -
      (1 - (u : ℂ) ^ 2 * v / 2) * (∫ ω, H ω ∂μ) =
        (∫ ω, R ω ∂μ) - c * (∫ ω, B ω ∂μ) := by
    rw [← integral_const_mul, ← integral_sub hHP (hHi.const_mul _)]
    simp_rw [heq]
    have hrq : Integrable (fun ω => R ω + q * A ω) μ := hR.add (hA.const_mul q)
    rw [integral_sub hrq (hB.const_mul c), integral_add hR (hA.const_mul q),
      integral_const_mul, integral_const_mul]
    change (∫ ω, R ω ∂μ) + q * (∫ ω, H ω * (Z ω : ℂ) ∂μ) -
      c * (∫ ω, B ω ∂μ) = _
    rw [h₁, mul_zero, add_zero]
  have hr : ‖∫ ω, R ω ∂μ‖ ≤ 4 * |u| ^ 3 * C₃ := by
    refine (norm_integral_le_of_norm_le (hZ3.const_mul (4 * |u| ^ 3)) (ae_of_all _ hRnorm)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  have hc : ‖c‖ = u ^ 2 / 2 := by
    simp only [c, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_two]
  rw [hrepr]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, hc]
  exact add_le_add hr (mul_le_mul_of_nonneg_left h₂ (by positivity))

end SBM
