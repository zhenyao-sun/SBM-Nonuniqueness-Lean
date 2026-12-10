import SBM.ConvolutionEnergy
import SBM.RegularizedMoments
import SBM.WalshTwelfthMixedLimit

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Squaring the L¹² norm of the regularized square-root coefficient
costs only the L⁶ norm of the input. The estimate is uniform in the
regularization parameter. -/
theorem eLpNorm_regularizedCoeff_twelve_sq_le_six {η : ℝ} (hη : 0 ≤ η) (u : Ω → ℝ) :
    eLpNorm (regularizedCoeff η ∘ u) 12 P ^ 2 ≤ eLpNorm u 6 P := by
  let σ := regularizedCoeff η ∘ u
  have he : eLpNorm (fun ω => ‖σ ω‖ ^ (2 : ℝ)) 6 P = eLpNorm σ 12 P ^ 2 := by
    rw [eLpNorm_norm_rpow _ (by norm_num : (0 : ℝ) < 2)]
    norm_num [ENNReal.rpow_ofNat]
  change eLpNorm σ 12 P ^ 2 ≤ eLpNorm u 6 P
  rw [← he]
  apply eLpNorm_mono
  intro ω
  rw [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs]
  simpa only [sq_abs, σ, Function.comp_apply] using regularizedCoeff_sq_le_abs hη (u ω)

/-- A deterministic multiplier separates out of the mixed Walsh
energy, leaving its squared kernel energy and the L⁶ field bound. -/
theorem walshMixedEnergy12_regularizedCoeff_mul_le {η : ℝ} (hη : 0 ≤ η)
    (weight : SpaceTime → ℝ) (hWeight : Measurable weight) (u : Field Ω) {M : ℝ≥0∞}
    (hMom : ∀ z, weight z ≠ 0 → eLpNorm (fun ω => u ω z.1 z.2) 6 P ≤ M) :
    walshMixedEnergy12 P (fun z => weight z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2)) ≤
      (∫⁻ z, ‖weight z‖ₑ ^ (2 : ℕ) ∂intensity) * M := by
  unfold walshMixedEnergy12
  rw [← lintegral_mul_const M (hWeight.enorm.pow_const _)]
  apply lintegral_mono
  intro z
  change eLpNorm (weight z • (fun ω => regularizedCoeff η (u ω z.1 z.2))) 12 P ^ 2 ≤ ‖weight z‖ₑ ^ 2 * M
  rw [eLpNorm_const_smul, mul_pow]
  by_cases hz : weight z = 0
  · simp [hz]
  · exact mul_le_mul_left' ((eLpNorm_regularizedCoeff_twelve_sq_le_six hη (fun ω => u ω z.1 z.2)).trans
      (hMom z hz)) _

/-- The mixed Walsh energy of the regularized heat integrand uses the
exact free-heat kernel energy on the finite time horizon. -/
theorem walshMixedEnergy12_regularizedConvolution_le {η t : ℝ} (hη : 0 ≤ η) (ht : 0 ≤ t)
    (u : Field Ω) (x : ℝ) {M : ℝ≥0∞}
    (hMom : ∀ z : SpaceTime, z.1 ∈ Ioo 0 t → eLpNorm (fun ω => u ω z.1 z.2) 6 P ≤ M) :
    walshMixedEnergy12 P (regularizedConvolutionIntegrand η u t x) ≤
      ENNReal.ofReal (Real.sqrt t / Real.sqrt Real.pi) * M := by
  have hKernel : (∫⁻ z, ‖convolutionKernel t x z‖ₑ ^ (2 : ℕ) ∂intensity) =
      ENNReal.ofReal (Real.sqrt t / Real.sqrt Real.pi) := by
    simp_rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_convolutionKernel ht x)
      (ae_of_all _ fun _ => sq_nonneg _), integral_sq_convolutionKernel ht x]
  rw [← hKernel]
  apply walshMixedEnergy12_regularizedCoeff_mul_le hη _ (measurable_convolutionKernel t x) u
  intro z hz
  apply hMom z
  by_contra h
  exact hz (if_neg h)

end SBM
