import SBM.RegularizedConvolution
import SBM.HeatKernelEstimates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set

namespace SBM

theorem measurable_convolutionKernel (t x : ℝ) : Measurable (convolutionKernel t x) := by
  have htime : Measurable fun p : SpaceTime => t - p.1 := measurable_const.sub measurable_fst
  have hspace : Measurable fun p : SpaceTime => x - p.2 := measurable_const.sub measurable_snd
  unfold convolutionKernel heatKernel
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)) ?_ measurable_const
  refine Measurable.ite (measurableSet_lt measurable_const htime) ?_ measurable_const
  exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul htime)).inv.mul
    (Real.continuous_exp.measurable.comp ((hspace.pow_const 2).neg.div
      (measurable_const.mul htime)))

private theorem integral_sq_convolutionKernel_slice {t x s : ℝ} :
    (∫ y, convolutionKernel t x (s, y) ^ 2) =
      (Ioo 0 t).indicator (fun s => (Real.sqrt Real.pi)⁻¹ / 2 *
        (Real.sqrt (t - s))⁻¹) s := by
  by_cases hs : s ∈ Ioo 0 t
  · have hlag : 0 < t - s := sub_pos.mpr hs.2
    simp only [convolutionKernel, if_pos (show 0 < s ∧ s < t from hs),
      indicator_of_mem hs]
    rw [integral_sq_heatKernel_sub hlag]
    simp only [heatKernel, if_pos (show 0 < 2 * (t - s) by positivity),
      zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [show 2 * Real.pi * (2 * (t - s)) = (4 * Real.pi) * (t - s) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
      show Real.sqrt 4 = 2 by
        convert Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ)) using 1; norm_num, mul_inv_rev, mul_inv_rev]
    ring
  · have hn : ¬(0 < s ∧ s < t) := hs
    simp [convolutionKernel, hn]

private theorem integrable_sq_convolutionKernel_slice (t x s : ℝ) :
    Integrable (fun y => convolutionKernel t x (s, y) ^ 2) := by
  by_cases hs : 0 < s ∧ s < t
  · have hlag := sub_pos.mpr hs.2
    have hsym (y : ℝ) : heatKernel (t - s) (y - x) = heatKernel (t - s) (x - y) := by
      rw [show y - x = -(x - y) by ring, heatKernel_neg]
    simpa only [convolutionKernel, if_pos hs, hsym, pow_two] using
      integrable_heatKernel_mul_heatKernel hlag hlag x x
  · simp [convolutionKernel, hs]

theorem invSqrt_lag_interval {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    IntegrableOn (fun r => (Real.sqrt (c - r))⁻¹) (Ioo a b) ∧
      (∫ r in Ioo a b, (Real.sqrt (c - r))⁻¹) =
        2 * (Real.sqrt (c - a) - Real.sqrt (c - b)) := by
  have hp : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) volume
      (c - b) (c - a) := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi : IntegrableOn (fun r => (c - r) ^ (-(1 / 2) : ℝ)) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp (by
      simpa only [sub_sub_cancel] using (hp.comp_sub_left c).symm)
  have heq : (fun r => (c - r) ^ (-(1 / 2) : ℝ)) =ᵐ[volume.restrict (Ioo a b)]
      fun r => (Real.sqrt (c - r))⁻¹ := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
    dsimp only
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (sub_nonneg.mpr (hr.2.le.trans hbc))]
  refine ⟨hi.congr heq, ?_⟩
  rw [integral_congr_ae heq.symm, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / 2) : ℝ)),
    integral_rpow (Or.inl (by norm_num : -1 < (-(1 / 2) : ℝ))),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  ring

theorem intensity_eq_prod :
    intensity = (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) := by
  rw [intensity, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The deterministic stochastic-convolution kernel has finite squared energy. -/
theorem integrable_sq_convolutionKernel {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Integrable (fun p => convolutionKernel t x p ^ 2) intensity := by
  rw [intensity_eq_prod]
  refine (integrable_prod_iff ((measurable_convolutionKernel t x).pow_const 2).aestronglyMeasurable).mpr ⟨ae_of_all _ (integrable_sq_convolutionKernel_slice t x), ?_⟩
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)), integral_sq_convolutionKernel_slice]
  apply Integrable.mono_measure _ Measure.restrict_le_self
  exact (integrable_indicator_iff measurableSet_Ioo).mpr ((invSqrt_lag_interval ht le_rfl).1.const_mul _)

/-- The squared space-time heat-kernel mass for the variance-`t` normalization. -/
theorem integral_sq_convolutionKernel {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (∫ p, convolutionKernel t x p ^ 2 ∂intensity) = Real.sqrt t / Real.sqrt Real.pi := by
  have hi := integrable_sq_convolutionKernel ht x
  rw [intensity_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_sq_convolutionKernel_slice]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo 0 t ⊆ Ioi 0 from fun _ h => h.1),
    integral_const_mul, (invSqrt_lag_interval ht le_rfl).2, sub_zero, sub_self, Real.sqrt_zero, sub_zero]
  ring

/-- The terminal kernel with its input times restricted to those after an
intermediate time. -/
noncomputable def delayedConvolutionKernel (a t x : ℝ) (p : SpaceTime) : ℝ :=
  if a < p.1 then convolutionKernel t x p else 0

theorem measurable_delayedConvolutionKernel (a t x : ℝ) :
    Measurable (delayedConvolutionKernel a t x) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_convolutionKernel t x) measurable_const

theorem integrable_sq_delayedConvolutionKernel {t : ℝ} (ht : 0 ≤ t) (a x : ℝ) :
    Integrable (fun p => delayedConvolutionKernel a t x p ^ 2) intensity := by
  have h := (integrable_sq_convolutionKernel ht x).indicator
    (measurableSet_lt (f := fun _ : SpaceTime => a) measurable_const measurable_fst)
  convert h using 1
  funext p
  by_cases hp : a < p.1 <;> simp [delayedConvolutionKernel, hp, Set.indicator]

private theorem integral_sq_delayedConvolutionKernel_slice {a t x s : ℝ} (ha : 0 ≤ a) :
    (∫ y, delayedConvolutionKernel a t x (s, y) ^ 2) =
      (Ioo a t).indicator (fun s => (Real.sqrt Real.pi)⁻¹ / 2 *
        (Real.sqrt (t - s))⁻¹) s := by
  by_cases hs : a < s
  · have hpos : 0 < s := ha.trans_lt hs
    simp only [delayedConvolutionKernel, if_pos hs, integral_sq_convolutionKernel_slice]
    by_cases hst : s < t
    · rw [indicator_of_mem (show s ∈ Ioo 0 t from ⟨hpos, hst⟩),
        indicator_of_mem (show s ∈ Ioo a t from ⟨hs, hst⟩)]
    · simp [Set.indicator, hst]
  · simp [delayedConvolutionKernel, Set.indicator, hs]

/-- Noise arriving after an intermediate time contributes exactly the
squared kernel mass for the remaining time length. -/
theorem integral_sq_delayedConvolutionKernel {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (x : ℝ) :
    (∫ p, delayedConvolutionKernel a t x p ^ 2 ∂intensity) =
      Real.sqrt (t - a) / Real.sqrt Real.pi := by
  have hi := integrable_sq_delayedConvolutionKernel (ha.trans hat) a x
  rw [intensity_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_sq_delayedConvolutionKernel_slice ha]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo a t ⊆ Ioi 0 from fun _ h => ha.trans_lt h.1),
    integral_const_mul, (invSqrt_lag_interval hat le_rfl).2, sub_self, Real.sqrt_zero, sub_zero]
  ring

/-- A uniform bound on the sample integrals gives an integral bound
against a nonnegative deterministic space-time weight. -/
theorem integral_noise_weight_mul_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [SFinite P] (w : SpaceTime → ℝ) (hw : Measurable w) (hwn : ∀ p, 0 ≤ w p)
    (hwi : Integrable w intensity)
    (D : Ω × SpaceTime → ℝ) (hm : Measurable D) (hn : ∀ z, 0 ≤ D z)
    {M : ℝ} (hi : ∀ p, Integrable (fun ω => D (ω, p)) P)
    (hb : ∀ p, (∫ ω, D (ω, p) ∂P) ≤ M) :
    Integrable (fun z => w z.2 * D z) (noiseProductMeasure P) ∧
      (∫ z, w z.2 * D z ∂noiseProductMeasure P) ≤ M * ∫ p, w p ∂intensity := by
  let g : Ω × SpaceTime → ℝ := fun z => w z.2 * D z
  have hg : Measurable g := (hw.comp measurable_snd).mul hm
  have hgn (z : Ω × SpaceTime) : 0 ≤ g z := mul_nonneg (hwn z.2) (hn z)
  have hslice (p : SpaceTime) :
      (∫ ω, g (ω, p) ∂P) = w p * ∫ ω, D (ω, p) ∂P :=
    integral_const_mul (w p) (fun ω => D (ω, p))
  have hupper (p : SpaceTime) : (∫ ω, g (ω, p) ∂P) ≤ w p * M := by
    rw [hslice]
    exact mul_le_mul_of_nonneg_left (hb p) (hwn p)
  have hB : Integrable (fun p => w p * M) intensity :=
    hwi.mul_const M
  have hA : Integrable (fun p => ∫ ω, g (ω, p) ∂P) intensity :=
    hB.mono' ((hg.comp measurable_swap).aestronglyMeasurable.integral_prod_right')
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (integral_nonneg (fun ω => hgn (ω, p)))]
        exact hupper p)
  have hgi : Integrable g (P.prod intensity) := by
    refine (integrable_prod_iff' hg.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun p => (hi p).const_mul (w p)), ?_⟩
    simpa only [Real.norm_of_nonneg (hgn _)] using hA
  refine ⟨hgi, ?_⟩
  calc
    _ = ∫ p, ∫ ω, g (ω, p) ∂P ∂intensity := integral_prod_symm _ hgi
    _ ≤ ∫ p, w p * M ∂intensity := integral_mono hA hB hupper
    _ = _ := by rw [integral_mul_const, mul_comm]

/-- A uniform mean-square bound controls integration against the squared convolution kernel. -/
theorem integral_convolutionEnergy_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [SFinite P] {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    (D : Ω × SpaceTime → ℝ) (hm : Measurable D) (hn : ∀ z, 0 ≤ D z)
    {M : ℝ} (hi : ∀ p, Integrable (fun ω => D (ω, p)) P)
    (hb : ∀ p, (∫ ω, D (ω, p) ∂P) ≤ M) :
    Integrable (fun z => convolutionKernel t x z.2 ^ 2 * D z) (noiseProductMeasure P) ∧
      (∫ z, convolutionKernel t x z.2 ^ 2 * D z ∂noiseProductMeasure P) ≤
        M * (Real.sqrt t / Real.sqrt Real.pi) := by
  simpa only [integral_sq_convolutionKernel ht] using
    integral_noise_weight_mul_le (fun p => convolutionKernel t x p ^ 2)
      ((measurable_convolutionKernel t x).pow_const 2) (fun _ => sq_nonneg _)
      (integrable_sq_convolutionKernel ht x) D hm hn hi hb

/-- The regularized Walsh convolution has a short-time Lipschitz bound in mean square. -/
theorem WhiteNoise.integral_sq_sub_regularizedConvolution_le {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {η : ℝ} (hη : 0 < η)
    (u v : Field Ω) {t : ℝ} (ht : 0 ≤ t) (x : ℝ)
    (g h : PredictableL2 F)
    (hg : g.val = regularizedConvolutionIntegrand η u t x)
    (hh : h.val = regularizedConvolutionIntegrand η v t x)
    (hm : Measurable (fun z : Ω × SpaceTime =>
      u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2))
    {M : ℝ}
    (hi : ∀ p : SpaceTime, Integrable (fun ω => (u ω p.1 p.2 - v ω p.1 p.2) ^ 2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, (u ω p.1 p.2 - v ω p.1 p.2) ^ 2 ∂P) ≤ M) :
    (∫ ω, (W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ^ 2 ∂P) ≤
      ((2 * Real.sqrt η)⁻¹ ^ 2 * (Real.sqrt t / Real.sqrt Real.pi)) * M := by
  obtain ⟨hdi, hdb⟩ := integral_convolutionEnergy_le ht x
    (fun z => (u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2) ^ 2)
    (hm.pow_const 2) (fun _ => sq_nonneg _) hi hb
  calc
    _ ≤ (2 * Real.sqrt η)⁻¹ ^ 2 * _ :=
      W.integral_sq_sub_regularizedConvolution hη u v t x g h hg hh hdi
    _ ≤ (2 * Real.sqrt η)⁻¹ ^ 2 * (M * (Real.sqrt t / Real.sqrt Real.pi)) :=
      mul_le_mul_of_nonneg_left hdb (sq_nonneg _)
    _ = _ := by ring

end SBM
