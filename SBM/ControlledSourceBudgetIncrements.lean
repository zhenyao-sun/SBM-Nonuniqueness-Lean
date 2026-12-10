import SBM.HeatFlowInitialDerivative
import SBM.PointMassHeatRestart
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- A spatial Lipschitz constant valid at every heat lag at least `δ`. -/
noncomputable def delayedKernelLipschitzConstant (δ : ℝ) : ℝ :=
  Real.sqrt 2 / Real.sqrt δ * heatKernel (2 * δ) 0

private theorem delayedKernelLipschitzConstant_nonneg (δ : ℝ) :
    0 ≤ delayedKernelLipschitzConstant δ :=
  mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (heatKernel_nonneg _ _)

private theorem abs_heatKernel_space_le_of_lag {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (x y : ℝ) :
    |heatKernel r x - heatKernel r y| ≤ delayedKernelLipschitzConstant δ * |x - y| := by
  have hr := hδ.trans_le hδr
  let L := delayedKernelLipschitzConstant δ
  have hd (z : ℝ) : ‖deriv (heatKernel r) z‖ ≤ L := by
    rw [Real.norm_eq_abs]
    refine (abs_deriv_heatKernel_le hr z).trans ?_
    have hn : Real.sqrt 2 / Real.sqrt r ≤ Real.sqrt 2 / Real.sqrt δ :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hδr)
    have hk : heatKernel (2 * r) z ≤ heatKernel (2 * δ) 0 :=
      (heatKernel_le_at_zero (by positivity) _).trans
        (heatKernel_zero_antitone (by positivity) (by linarith))
    exact mul_le_mul hn hk (heatKernel_nonneg _ _) (by positivity)
  have hM (a b : ℝ) (h : a ≤ b) :
      |heatKernel r b - heatKernel r a| ≤ L * (b - a) := by
    simpa only [Real.norm_eq_abs] using
      norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := b) (f := heatKernel r)
        (fun z _ => ((hasDerivAt_heatKernel hr z).differentiableAt.hasDerivAt).hasDerivWithinAt)
        (fun z _ => hd z) b ⟨h, le_rfl⟩
  rcases le_total y x with h | h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using hM y x h
  · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact hM x y h

private theorem abs_heatKernel_time_le_of_lag {δ r h : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hh : 0 ≤ h) (x : ℝ) :
    |heatKernel (r + h) x - heatKernel r x| ≤
      delayedKernelLipschitzConstant δ * (∫ z, |z| ∂pointSourceStandardGaussian) * Real.sqrt h := by
  rcases hh.eq_or_lt with he | hh
  · rw [← he, add_zero, sub_self, abs_zero, Real.sqrt_zero, mul_zero]
  have hr := hδ.trans_le hδr
  have hsem : heatFlow (heatKernel r) h x = heatKernel (r + h) x := by
    simpa only [sub_zero, add_comm h r] using heatFlow_heatKernel_translate hr hh.le x 0
  rw [← hsem, heatFlow_eq_standardGaussian _ hh]
  have hF : Integrable (fun z => heatKernel r (Real.sqrt h * z + x)) pointSourceStandardGaussian :=
    (integrable_const (heatKernel r 0)).mono'
      ((continuous_heatKernel hr).comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
        exact heatKernel_le_at_zero hr _)
  have hZ : Integrable (fun z : ℝ => |z|) pointSourceStandardGaussian := by
    simpa only [pow_one] using integrable_abs_pow_pointSourceStandardGaussian 1
  have hi := hF.sub (integrable_const (heatKernel r x))
  have he : (∫ z, heatKernel r (Real.sqrt h * z + x) ∂pointSourceStandardGaussian) - heatKernel r x =
      ∫ z, heatKernel r (Real.sqrt h * z + x) - heatKernel r x ∂pointSourceStandardGaussian := by
    rw [integral_sub hF (integrable_const _)]
    simp
  rw [he]
  calc
    _ ≤ ∫ z, |heatKernel r (Real.sqrt h * z + x) - heatKernel r x| ∂pointSourceStandardGaussian :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z, (delayedKernelLipschitzConstant δ * Real.sqrt h) * |z| ∂pointSourceStandardGaussian := by
      refine integral_mono hi.abs (hZ.const_mul _) fun z => ?_
      have h := abs_heatKernel_space_le_of_lag hδ hδr (Real.sqrt h * z + x) x
      rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h
      exact h.trans_eq (by ring)
    _ = _ := by rw [integral_const_mul]; ring

/-- Heat propagation of the actual signed source on a fixed time slab.
The underlying measure is the same (L^1) variation measure as the
archived stopped source budget. -/
noncomputable def budgetedSourceConvolution (F : SpaceTime → ℝ) (a b t x : ℝ) : ℝ :=
  ∫ p, heatKernel (t - p.1) (x - p.2) * F p ∂((volume.restrict (Ioc a b)).prod volume)

/-- Exact linear dependence on the (L^1) variation budget of a stopped
source. After a positive lag, one gains a spatial Lipschitz and a
square-root temporal bound, uniformly in the source regularization. -/
theorem budgetedSourceConvolution_after_lag_increment
    {F : SpaceTime → ℝ} {a b δ s t m : ℝ} (hδ : 0 < δ)
    (hgap : b + δ ≤ s) (hst : s ≤ t) (x y : ℝ)
    (hF : Integrable F ((volume.restrict (Ioc a b)).prod volume))
    (hm : (∫ r in Ioc a b, ∫ z, |F (r, z)|) ≤ m) :
    |budgetedSourceConvolution F a b t x - budgetedSourceConvolution F a b s y| ≤
      m * delayedKernelLipschitzConstant δ *
        (|x - y| + (∫ z, |z| ∂pointSourceStandardGaussian) * Real.sqrt (t - s)) := by
  let ν := (volume.restrict (Ioc a b)).prod (volume : Measure ℝ)
  let K (u z : ℝ) (p : SpaceTime) := heatKernel (u - p.1) (z - p.2)
  let L := delayedKernelLipschitzConstant δ
  let C := ∫ z, |z| ∂pointSourceStandardGaussian
  let B := L * (|x - y| + C * Real.sqrt (t - s))
  have hB : 0 ≤ B := mul_nonneg (delayedKernelLipschitzConstant_nonneg δ)
    (add_nonneg (abs_nonneg _) (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (Real.sqrt_nonneg _)))
  have hae : ∀ᵐ p ∂ν, p.1 ∈ Ioc a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => ae_of_all _ fun _ => hr
  have hK (u z : ℝ) (hsu : s ≤ u) : Integrable (fun p => K u z p * F p) ν := by
    have hmK : Measurable (K u z) :=
      measurable_heatKernel_parameters.comp ((measurable_const.sub measurable_fst).prodMk
        (measurable_const.sub measurable_snd))
    refine (hF.abs.const_mul (heatKernel δ 0)).mono' (hmK.aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (hae.mono fun p hp => ?_)
    have hlag : δ ≤ u - p.1 := by linarith [hp.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right
      ((heatKernel_le_at_zero (hδ.trans_le hlag) _).trans (heatKernel_zero_antitone hδ hlag)) (abs_nonneg _)
  have hdom : ∀ᵐ p ∂ν, |(K t x p - K s y p) * F p| ≤ B * |F p| := by
    filter_upwards [hae] with p hp
    have hlag : δ ≤ s - p.1 := by linarith [hp.2]
    have htlag : δ ≤ t - p.1 := by linarith [hp.2]
    have hpoint : |K t x p - K s y p| ≤ B := by
      have hx := abs_heatKernel_space_le_of_lag hδ htlag (x - p.2) (y - p.2)
      rw [show x - p.2 - (y - p.2) = x - y by ring] at hx
      have ht := abs_heatKernel_time_le_of_lag hδ hlag (sub_nonneg.mpr hst) (y - p.2)
      rw [show s - p.1 + (t - s) = t - p.1 by ring] at ht
      calc
        _ ≤ |K t x p - K t y p| + |K t y p - K s y p| := abs_sub_le _ _ _
        _ ≤ _ := (add_le_add hx ht).trans_eq (by dsimp [B, L, C]; ring)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hpoint (abs_nonneg _)
  have hdiff : Integrable (fun p => (K t x p - K s y p) * F p) ν := by
    simpa only [sub_mul, Pi.sub_apply] using (hK t x hst).sub (hK s y le_rfl)
  have hmass : (∫ p, |F p| ∂ν) ≤ m := by
    rw [integral_prod _ hF.abs]
    exact hm
  change |(∫ p, K t x p * F p ∂ν) - (∫ p, K s y p * F p ∂ν)| ≤ _
  rw [← integral_sub (hK t x hst) (hK s y le_rfl)]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∫ p, |(K t x p - K s y p) * F p| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ p, B * |F p| ∂ν := integral_mono_ae hdiff.abs (hF.abs.const_mul _) hdom
    _ ≤ B * m := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hmass hB
    _ = _ := by dsimp [B, L, C]; ring

end SBM
