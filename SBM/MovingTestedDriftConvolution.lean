import SBM.TestedDriftConvolution
import SBM.WalshMovingHeatTest
import SBM.WalshCrossRate

open Filter Function MeasureTheory Set
open scoped NNReal

namespace SBM

private theorem abs_testedHeatKernel_le {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ}
    (hB : ∀ x, |φ x| ≤ B) (t : ℝ) (p : SpaceTime) : |testedHeatKernel φ t p| ≤ B := by
  by_cases hp : 0 < p.1 ∧ p.1 < t
  · simpa only [testedHeatKernel, if_pos hp] using abs_heatFlow_le hφ hB (t - p.1) p.2
  · simpa only [testedHeatKernel, if_neg hp, abs_zero] using (abs_nonneg (φ 0)).trans (hB 0)

set_option maxHeartbeats 1600000 in
/-- The moving kernel identity passes to the deterministic convolution
of any integrable signed source. The direct test of the source
appears with the same multiplier as its stochastic counterpart. -/
theorem testedDriftConvolution_moving_identity
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    {ψ₀ ψ₁ : ℝ → ℝ} (hψ₀ : Measurable ψ₀) (hψ₁ : Measurable ψ₁)
    {B₀ B₁ : ℝ} (hB₀ : ∀ x, |ψ₀ x| ≤ B₀) (hB₁ : ∀ x, |ψ₁ x| ≤ B₁)
    (φ : ℝ≥0 → ℝ → ℝ) (hφ : Measurable (fun z : ℝ≥0 × ℝ => φ z.1 z.2))
    {B : ℝ} (hB : ∀ s x, |φ s x| ≤ B)
    (J : SpaceTime → ℝ)
    (hKernel : ∀ p, testedHeatKernel ψ₁ t p - testedHeatKernel ψ₀ a p - J p =
      ∫ s in a..t, testedHeatKernel (φ s.toNNReal) s.toNNReal p)
    {q : SpaceTime → ℝ} (hq : Measurable q) (hI : Integrable q intensity) :
    let Z (s x : ℝ) := ∫ p, convolutionKernel s x p * q p ∂intensity
    IntervalIntegrable (fun s => ∫ x, φ s.toNNReal x * Z s x) volume a t ∧
    (∫ x, ψ₁ x * Z t x) - (∫ x, ψ₀ x * Z a x) =
      (∫ p, J p * q p ∂intensity) + ∫ s in a..t, ∫ x, φ s.toNNReal x * Z s x := by
  intro Z
  let ν := (volume : Measure ℝ).restrict (Ioc a t)
  letI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let K (p : ℝ × SpaceTime) := testedHeatKernel (φ p.1.toNNReal) p.1.toNNReal p.2
  have hKm : Measurable K := (measurable_movingTestedHeatKernel hφ).comp
    ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  have hφm (s : ℝ≥0) : Measurable (φ s) := hφ.comp (measurable_const.prodMk measurable_id)
  have hKB (p : ℝ × SpaceTime) : |K p| ≤ B :=
    abs_testedHeatKernel_le (hφm _) (hB _) _ _
  have hKq : Integrable (fun p => K p * q p.2) (ν.prod intensity) := by
    apply ((integrable_const (1 : ℝ)).mul_prod (hI.abs.const_mul B)).mono'
      (hKm.mul (hq.comp measurable_snd)).aestronglyMeasurable
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_mul, one_mul]
      exact mul_le_mul_of_nonneg_right (hKB p) (abs_nonneg _)
  have hTime : ∀ᵐ s ∂ν, (∫ p, K (s, p) * q p ∂intensity) = ∫ x, φ s.toNNReal x * Z s x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc a t)] with s hs
    have h0 : 0 ≤ s := ha.trans hs.1.le
    simpa only [K, Real.coe_toNNReal s h0, Z] using
      (testedDriftConvolution_eq_kernel (hφm s.toNNReal) (hB s.toNNReal) s hq hI).symm
  have hbI : IntervalIntegrable (fun s => ∫ x, φ s.toNNReal x * Z s x) volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).2 (hKq.integral_prod_left.congr hTime)
  have hi₀ := hI.bdd_mul (measurable_testedHeatKernel hψ₀ a).aestronglyMeasurable
    ⟨B₀, fun p => by rw [Real.norm_eq_abs]; exact abs_testedHeatKernel_le hψ₀ hB₀ _ _⟩
  have hi₁ := hI.bdd_mul (measurable_testedHeatKernel hψ₁ t).aestronglyMeasurable
    ⟨B₁, fun p => by rw [Real.norm_eq_abs]; exact abs_testedHeatKernel_le hψ₁ hB₁ _ _⟩
  have he (p : SpaceTime) :
      testedHeatKernel ψ₁ t p * q p - testedHeatKernel ψ₀ a p * q p =
      J p * q p + ∫ s, K (s, p) * q p ∂ν := by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hat]
    change _ = J p * q p + (∫ s in a..t, testedHeatKernel (φ s.toNNReal) s.toNNReal p) * q p
    rw [← hKernel p]
    ring
  have hJq : Integrable (fun p => J p * q p) intensity := by
    refine ((hi₁.sub hi₀).sub hKq.integral_prod_right).congr (ae_of_all _ fun p => ?_)
    change (testedHeatKernel ψ₁ t p * q p - testedHeatKernel ψ₀ a p * q p) -
      (∫ s, K (s, p) * q p ∂ν) = _
    rw [he, add_sub_cancel_right]
  refine ⟨hbI, ?_⟩
  rw [show (∫ x, ψ₁ x * Z t x) = ∫ p, testedHeatKernel ψ₁ t p * q p ∂intensity from
      testedDriftConvolution_eq_kernel hψ₁ hB₁ t hq hI,
    show (∫ x, ψ₀ x * Z a x) = ∫ p, testedHeatKernel ψ₀ a p * q p ∂intensity from
      testedDriftConvolution_eq_kernel hψ₀ hB₀ a hq hI,
    ← integral_sub hi₁ hi₀]
  change (∫ p, testedHeatKernel ψ₁ t p * q p - testedHeatKernel ψ₀ a p * q p ∂intensity) = _
  simp_rw [he]
  rw [integral_add hJq hKq.integral_prod_right,
    ← integral_prod_symm _ hKq, integral_prod _ hKq,
    intervalIntegral.integral_of_le hat, integral_congr_ae hTime]

end SBM
