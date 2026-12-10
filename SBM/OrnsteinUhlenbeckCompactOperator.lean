import SBM.GaussianSquareIntegralOperator
import SBM.OrnsteinUhlenbeckEndpointContinuity
import SBM.OrnsteinUhlenbeckReversibility

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- The (L^2) row of the positive-time killed kernel at a given starting
point. -/
noncomputable def ouGaussianRow {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x : ℝ) : GaussianL2 :=
  (ouKilledReferenceKernel_row_memLp_two hF hFB ht x).toLp (ouKilledReferenceKernel F B t x)

theorem ouGaussianRow_coe_ae {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ⇑(ouGaussianRow hF hFB ht x) =ᵐ[pointSourceStandardGaussian] ouKilledReferenceKernel F B t x :=
  (ouKilledReferenceKernel_row_memLp_two hF hFB ht x).coeFn_toLp

private theorem ouGaussianRow_norm_sq {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ‖ouGaussianRow hF hFB ht x‖ ^ 2 =
      ∫ y, ouKilledReferenceKernel F B t x y ^ 2 ∂pointSourceStandardGaussian := by
  rw [gaussianL2_norm_sq]
  exact integral_congr_ae ((ouGaussianRow_coe_ae hF hFB ht x).mono fun y hy => by dsimp only; rw [hy])

/-- The pointwise kernel continuity lifts to continuity of its rows in
Gaussian (L^2). -/
theorem continuous_ouGaussianRow {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) :
    Continuous (ouGaussianRow hF hFB ht) := by
  let K := ouKilledReferenceKernel F B t
  let W := ouGaussianRow hF hFB ht
  have hc : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := continuous_ouKilledReferenceKernel hF hFB ht
  have hsize {R x : ℝ} (hx : |x| ≤ R) (y : ℝ) :
      |K x y| ≤ heatKernel (ouVariance t) 0 / heatKernel 1 R := by
    obtain ⟨h₀, h₁⟩ := ouKilledReferenceKernel_bounds hF hFB ht x y
    have hp := (mul_nonneg (Real.exp_pos _).le (freeOUReferenceKernel_pos ht x y).le).trans h₀
    rw [abs_of_nonneg hp]
    exact h₁.trans (freeOUReferenceKernel_le_compact_start ht hx y)
  apply continuous_iff_continuousAt.mpr
  intro x
  let C := heatKernel (ouVariance t) 0 / heatKernel 1 (|x| + 1)
  let g : ℝ → ℝ → ℝ := fun z y => (K z y - K x y) ^ 2
  have hdiff (z : ℝ) :
      dist (W z) (W x) ^ 2 = ∫ y, g z y ∂pointSourceStandardGaussian := by
    rw [dist_eq_norm, gaussianL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (W z) (W x), ouGaussianRow_coe_ae hF hFB ht z,
      ouGaussianRow_coe_ae hF hFB ht x] with y hy h₁ h₂
    change ((W z - W x) y) ^ 2 = (K z y - K x y) ^ 2
    rw [hy, Pi.sub_apply, h₁, h₂]
  have hcont : ContinuousAt (fun z => ∫ y, g z y ∂pointSourceStandardGaussian) x := by
    refine continuousAt_of_dominated (bound := fun _ => (2 * C) ^ 2)
      (Eventually.of_forall fun z => ?_) ?_ (integrable_const _) ?_
    · have hz : Continuous (fun y : ℝ => (z, y)) := continuous_const.prodMk continuous_id
      have hx : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
      exact (((hc.comp hz).sub (hc.comp hx)).pow 2).measurable.aestronglyMeasurable
    · have he : ∀ᶠ z : ℝ in 𝓝 x, |z| < |x| + 1 :=
        continuous_abs.continuousAt.eventually_lt continuousAt_const (by linarith)
      exact he.mono fun z hz => ae_of_all _ fun y => by
        change ‖(K z y - K x y) ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have ha : |K z y| ≤ C := hsize hz.le y
        have hb : |K x y| ≤ C := hsize (show |x| ≤ |x| + 1 by linarith) y
        exact (abs_sub _ _).trans (by linarith)
    · exact ae_of_all _ fun y => by
        have hm : Continuous (fun z : ℝ => (z, y)) := continuous_id.prodMk continuous_const
        exact (((hc.comp hm).sub (continuous_const (y := K x y))).pow 2).continuousAt
  have hzero : (∫ y, g x y ∂pointSourceStandardGaussian) = 0 := by simp [g]
  have hLim := hcont.tendsto
  rw [hzero] at hLim
  have hLim' : Tendsto (fun z => dist (W z) (W x)) (𝓝 x) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hLim
    simp only [Real.sqrt_zero, Function.comp_def, ← hdiff,
      Real.sqrt_sq (dist_nonneg)] at h
    exact h
  exact tendsto_iff_dist_tendsto_zero.mpr hLim'

theorem memLp_ouGaussianRow {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) :
    MemLp (ouGaussianRow hF hFB ht) 2 pointSourceStandardGaussian := by
  have hm := (continuous_ouGaussianRow hF hFB ht).stronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  simp_rw [ouGaussianRow_norm_sq]
  have hi := (ouKilledReferenceKernel_memLp_two hF hFB ht).1.integrable_sq
  have hh := ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).2
  simpa only [Real.norm_of_nonneg (sq_nonneg (ouKilledReferenceKernel F B t _ _))] using hh

/-- The compact Gaussian Hilbert-space operator with the killed OU kernel. -/
noncomputable def ouKilledL2Operator {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) : GaussianL2 →L[ℝ] GaussianL2 :=
  gaussianRowOperator ((memLp_ouGaussianRow hF hFB ht).toLp (ouGaussianRow hF hFB ht))

theorem isCompactOperator_ouKilledL2Operator {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) :
    IsCompactOperator (ouKilledL2Operator hF hFB ht) :=
  isCompactOperator_gaussianRowOperator _

theorem ouKilledL2Operator_apply_ae {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (f : GaussianL2) :
    ⇑(ouKilledL2Operator hF hFB ht f) =ᵐ[pointSourceStandardGaussian]
      fun x => ∫ y, ouKilledReferenceKernel F B t x y * f y ∂pointSourceStandardGaussian := by
  let W := (memLp_ouGaussianRow hF hFB ht).toLp (ouGaussianRow hF hFB ht)
  filter_upwards [gaussianRowOperator_apply_ae W f, (memLp_ouGaussianRow hF hFB ht).coeFn_toLp]
    with x hx hy
  change gaussianRowOperator W f x = _
  rw [hx, show W x = ouGaussianRow hF hFB ht x from hy, L2.inner_def]
  exact integral_congr_ae ((ouGaussianRow_coe_ae hF hFB ht x).mono fun y hy => by
    change inner ℝ (f y) (ouGaussianRow hF hFB ht x y) = _
    rw [hy]
    simp [RCLike.inner_apply])

end SBM
