import SBM.WalshFubini
import SBM.PredictableConvolution
import SBM.WalshConvolutionContinuity

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

private noncomputable def PredictableL2.scale (r : ℝ) (g : PredictableL2 F) : PredictableL2 F where
  val := fun z => r * g.val z
  predictable := measurable_const.mul g.predictable
  squareIntegrable := g.squareIntegrable.const_mul r

private theorem WhiteNoise.domainElement_scale (W : WhiteNoise F) (r : ℝ) (g : PredictableL2 F) :
    W.walshDomainElement (g.scale r) = r • W.walshDomainElement g := by
  apply Subtype.ext
  exact MemLp.toLp_const_smul r g.squareIntegrable

private theorem WhiteNoise.integral_scale (W : WhiteNoise F) (r : ℝ) (g : PredictableL2 F) :
    W.walshIntegral.integral (g.scale r) = r • W.walshIntegral.integral g := by
  rw [← W.walshLinearIsometry_domainElement, W.domainElement_scale, map_smul,
    W.walshLinearIsometry_domainElement]

private theorem WhiteNoise.continuous_domain_spatial (W : WhiteNoise F)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable c) {M : ℝ}
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    {s : ℝ} (hs : 0 ≤ s) (g : ℝ → PredictableL2 F)
    (hg : ∀ y z, (g y).val z = convolutionKernel s y z.2 * c z) :
    Continuous (fun y => W.walshDomainElement (g y)) := by
  apply W.walshLinearIsometry.isometry.comp_continuous_iff.mp
  change Continuous (fun y => W.walshLinearIsometry (W.walshDomainElement (g y)))
  simp_rw [W.walshLinearIsometry_domainElement]
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  let B (y : ℝ) := M * ∫ p, (convolutionKernel s y p - convolutionKernel s x p) ^ 2 ∂intensity
  have hBc : Continuous B :=
    continuous_const.mul (continuous_integral_sq_sub_convolutionKernel_space hs x)
  have hBx : B x = 0 := by simp [B]
  have hroot : Tendsto (fun y => Real.sqrt (B y)) (𝓝 x) (𝓝 0) := by
    simpa [hBx] using (hBc.sqrt.continuousAt (x := x)).tendsto
  refine tendsto_const_nhds.squeeze hroot (fun _ => dist_nonneg) (fun y => ?_)
  apply Real.le_sqrt_of_sq_le
  rw [dist_sq_L2_eq_integral]
  exact W.integral_sq_sub_walshConvolution_le c hc hi hb hs hs y x (g y) (g x) (hg y) (hg x)

private theorem measurable_spatial_convolutionKernel (s : ℝ) :
    Measurable (fun z : ℝ × (Ω × SpaceTime) => convolutionKernel s z.1 z.2.2) := by
  have hm : Measurable (fun z : ℝ × (Ω × SpaceTime) => (z.2.2.1, z.2.2.2 - z.1)) := by fun_prop
  have heq (z : ℝ × (Ω × SpaceTime)) : convolutionKernel s 0 (z.2.2.1, z.2.2.2 - z.1) =
      convolutionKernel s z.1 z.2.2 := by
    simp [convolutionKernel]
  simpa only [Function.comp_def, heq] using (measurable_convolutionKernel s 0).comp hm

private theorem WhiteNoise.integrable_weight_domain (W : WhiteNoise F)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable c) {M : ℝ}
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    {s : ℝ} (hs : 0 ≤ s) {w : ℝ → ℝ} (hw : Continuous w) (hwi : Integrable w)
    (g : ℝ → PredictableL2 F)
    (hg : ∀ y z, (g y).val z = convolutionKernel s y z.2 * c z) :
    Integrable (fun y => W.walshDomainElement ((g y).scale (w y))) := by
  let G (y : ℝ) := (g y).scale (w y)
  have hGm : Continuous (fun y => W.walshDomainElement (G y)) := by
    simp_rw [G, W.domainElement_scale]
    exact hw.smul (W.continuous_domain_spatial c hc hi hb hs g hg)
  letI : SecondCountableTopologyEither ℝ W.walshOperator.domain :=
    secondCountableTopologyEither_of_left _ _
  let C := Real.sqrt (M * (Real.sqrt s / Real.sqrt Real.pi))
  refine (hwi.abs.mul_const C).mono'
    hGm.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  change ‖W.walshDomainElement ((g y).scale (w y))‖ ≤ |w y| * C
  rw [W.domainElement_scale, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.le_sqrt_of_sq_le
  have hnorm : ‖W.walshDomainElement (g y)‖ ^ 2 =
      ∫ ω, W.walshIntegral.integral (g y) ω ^ 2 ∂P := by
    rw [← W.walshLinearIsometry.norm_map, W.walshLinearIsometry_domainElement,
      ← dist_zero_right, dist_sq_L2_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    simp only [hω, Pi.zero_apply, sub_zero]
  rw [hnorm, W.integral_sq_walshIntegral]
  simp_rw [hg, mul_pow]
  exact (integral_convolutionEnergy_le hs y (fun z => c z ^ 2)
    (hc.pow_const 2) (fun _ => sq_nonneg _) hi hb).2

/-- The spatially weighted family of Walsh integrals is Bochner
integrable in L² for every continuous integrable test. -/
theorem WhiteNoise.integrable_weight_smul_walshConvolution (W : WhiteNoise F)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable c) {M : ℝ}
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    {s : ℝ} (hs : 0 ≤ s) {w : ℝ → ℝ} (hw : Continuous w) (hwi : Integrable w)
    (g : ℝ → PredictableL2 F)
    (hg : ∀ y z, (g y).val z = convolutionKernel s y z.2 * c z) :
    Integrable (fun y => w y • W.walshIntegral.integral (g y)) := by
  have hG := W.integrable_weight_domain c hc hi hb hs hw hwi g hg
  have h := W.walshLinearIsometry.toContinuousLinearMap.integrable_comp hG
  change Integrable (fun y => W.walshLinearIsometry (W.walshDomainElement ((g y).scale (w y)))) at h
  simpa only [W.walshLinearIsometry_domainElement, W.integral_scale] using h

/-- Integrating the stochastic convolution against a continuous
integrable spatial test commutes with the Walsh integral. -/
theorem WhiteNoise.integral_weight_smul_walshConvolution (W : WhiteNoise F)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable c) {M : ℝ}
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    {s : ℝ} (hs : 0 ≤ s) {w : ℝ → ℝ} (hw : Continuous w) (hwi : Integrable w)
    (g : ℝ → PredictableL2 F)
    (hg : ∀ y z, (g y).val z = convolutionKernel s y z.2 * c z)
    (h : PredictableL2 F)
    (hh : ∀ z, h.val z = (∫ y, w y * convolutionKernel s y z.2) * c z) :
    W.walshIntegral.integral h =
      ∫ y, w y • W.walshIntegral.integral (g y) := by
  classical
  let G (y : ℝ) := (g y).scale (w y)
  have hG := W.integrable_weight_domain c hc hi hb hs hw hwi g hg
  let f (z : ℝ × (Ω × SpaceTime)) := w z.1 * (convolutionKernel s z.1 z.2.2 * c z.2)
  have hf : Measurable f :=
    (hw.measurable.comp measurable_fst).mul (measurable_spatial_convolutionKernel s |>.mul
      (hc.comp measurable_snd))
  have havg : h.val = fun z => ∫ y, f (y, z) := by
    funext z
    rw [hh, ← integral_mul_const]
    simp only [f, mul_assoc]
  have heq := W.walshIntegral_parameter_integral G hG f hf.aestronglyMeasurable
    (ae_of_all _ fun y => ae_of_all _ fun z => by simp [G, PredictableL2.scale, f, hg]) h havg
  simpa only [G, W.integral_scale] using heq

/-- Propagating the stochastic convolution by the deterministic heat
semigroup gives exactly the part of the later convolution driven by
noise strictly before the earlier time. The equality is in L². -/
theorem WhiteNoise.integral_heatKernel_smul_walshConvolution (W : WhiteNoise F)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable c) {M : ℝ}
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (x : ℝ)
    (g : ℝ → PredictableL2 F)
    (hg : ∀ y z, (g y).val z = convolutionKernel s y z.2 * c z)
    (h : PredictableL2 F) (hh : ∀ z, h.val z = convolutionKernel t x z.2 * c z) :
    let past : Set (Ω × SpaceTime) := {z | 0 < z.2.1 ∧ z.2.1 < s}
    let hpast : MeasurableSet[F.predictable] past := by
      convert F.predictable_spaceTime (B := Iio s ×ˢ (univ : Set ℝ))
        (measurableSet_Iio.prod MeasurableSet.univ) using 1
      ext z
      simp [past]
    W.walshIntegral.integral (h.restrict past hpast) =
      ∫ y, heatKernel (t - s) (x - y) • W.walshIntegral.integral (g y) := by
  classical
  intro past hpast
  let w (y : ℝ) := heatKernel (t - s) (x - y)
  have hw : Continuous w := (continuous_heatKernel (sub_pos.mpr hst)).comp
    (continuous_const.sub continuous_id)
  apply W.integral_weight_smul_walshConvolution c hc hi hb hs hw
    (integrable_heatKernel_sub (sub_pos.mpr hst) x) g hg
  intro z
  by_cases hz : z ∈ past
  · have htz : 0 < z.2.1 ∧ z.2.1 < t := ⟨hz.1, hz.2.trans hst⟩
    change past.indicator h.val z = _
    rw [indicator_of_mem hz, hh]
    simp only [convolutionKernel, if_pos htz]
    have hspos : 0 < z.2.1 ∧ z.2.1 < s := hz
    simp only [w, if_pos hspos]
    rw [integral_heatKernel_mul_heatKernel (sub_pos.mpr hst) (sub_pos.mpr hz.2),
      show t - s + (s - z.2.1) = t - z.2.1 by ring]
  · have hn : ¬(0 < z.2.1 ∧ z.2.1 < s) := hz
    change past.indicator h.val z = _
    simp [indicator_of_notMem hz, convolutionKernel, hn]

end SBM
