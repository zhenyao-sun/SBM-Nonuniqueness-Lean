import SBM.WalshTestedHeat
import SBM.PointMassHeatRestart

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace SBM

open private WhiteNoise.norm_walshConvolution_le from SBM.WalshTestedHeat

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P}

/-- A time-varying family of deterministic spatial heat tests is
continuous in the stochastic integration norm under a common L¹ envelope. -/
theorem WhiteNoise.continuous_walshMovingTestedHeat (W : WhiteNoise F)
    (φ : ℝ≥0 → ℝ → ℝ) (hφ : Continuous (fun p : ℝ≥0 × ℝ => φ p.1 p.2))
    {D : ℝ → ℝ} (hD : Integrable D) (hφD : ∀ t x, |φ t x| ≤ D x)
    {B : ℝ} (hB : ∀ t x, |φ t x| ≤ B)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hM : 0 ≤ M) (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M) :
    let hφC (t : ℝ≥0) : Continuous (φ t) :=
      hφ.comp (continuous_const.prodMk continuous_id)
    let hφI (t : ℝ≥0) : Integrable (φ t) := hD.mono'
      (hφC t).aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hφD t x))
    Continuous (fun t : ℝ≥0 => W.walshIntegral.integral
      (PredictableL2.ofTestedHeat (φ t) (hφC t).measurable (hφI t) (hB t) t c hc hi hb)) := by
  intro hφC hφI
  let g (p : ℝ≥0 × ℝ) := PredictableL2.ofHeatWeight p.1.coe_nonneg p.2 c hc hi hb
  have hG (p : ℝ≥0 × ℝ) (z : Ω × SpaceTime) :
      (g p).val z = convolutionKernel p.1 p.2 z.2 * c z := rfl
  have hc' := hc.mono F.predictable_le le_rfl
  have hCont := W.continuous_walshConvolution c hc' hM hi hb g hG
  have hEq (t : ℝ≥0) : W.walshIntegral.integral
      (PredictableL2.ofTestedHeat (φ t) (hφC t).measurable (hφI t) (hB t) t c hc hi hb) =
        ∫ x, φ t x • W.walshIntegral.integral (g (t, x)) :=
    W.integral_testedHeat (hφC t) (hφI t) (hB t) t.coe_nonneg c hc hi hb
      (fun x => g (t, x)) (fun x z => hG (t, x) z)
  simp_rw [hEq]
  rw [continuous_iff_continuousAt]
  intro t
  let bound := Real.sqrt (M * (Real.sqrt (t + 1 : ℝ≥0) / Real.sqrt Real.pi))
  apply continuousAt_of_dominated (bound := fun x => D x * bound)
  · apply Eventually.of_forall
    intro s
    exact ((hφC s).smul (hCont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · filter_upwards [gt_mem_nhds (lt_add_of_pos_right t (by norm_num : (0 : ℝ≥0) < 1))] with s hs
    apply ae_of_all
    intro x
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul (hφD s x) _ (norm_nonneg _) ((abs_nonneg _).trans (hφD s x))
    refine (WhiteNoise.norm_walshConvolution_le W c hc' hi hb s.coe_nonneg x (g (s, x)) (hG (s, x))).trans ?_
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hs.le)) (Real.sqrt_nonneg _)) hM)
  · exact hD.mul_const bound
  · exact ae_of_all _ fun x =>
      ((hφ.comp (continuous_id.prodMk continuous_const)).smul
        (hCont.comp (continuous_id.prodMk continuous_const))).continuousAt

/-- Measurability of the tested heat kernel with a moving spatial test
follows directly from the integral against the space-time heat kernel. -/
theorem measurable_movingTestedHeatKernel {φ : ℝ≥0 → ℝ → ℝ}
    (hφ : Measurable (fun z : ℝ≥0 × ℝ => φ z.1 z.2)) :
    Measurable (fun p : ℝ≥0 × SpaceTime => testedHeatKernel (φ p.1) p.1 p.2) := by
  have hK : Measurable (fun z : (ℝ≥0 × SpaceTime) × ℝ =>
      convolutionKernel z.1.1 z.2 z.1.2) := by
    unfold convolutionKernel
    have ht : Measurable (fun z : (ℝ≥0 × SpaceTime) × ℝ => (z.1.1 : ℝ)) :=
      (continuous_subtype_val.measurable).comp measurable_fst.fst
    have hr : Measurable (fun z : (ℝ≥0 × SpaceTime) × ℝ => z.1.2.1) :=
      measurable_fst.snd.fst
    have hy : Measurable (fun z : (ℝ≥0 × SpaceTime) × ℝ => z.1.2.2) :=
      measurable_fst.snd.snd
    exact Measurable.ite ((measurableSet_lt measurable_const hr).inter (measurableSet_lt hr ht))
      (measurable_heatKernel_parameters.comp ((ht.sub hr).prodMk (measurable_snd.sub hy))) measurable_const
  have hf : Measurable (fun z : (ℝ≥0 × SpaceTime) × ℝ =>
      φ z.1.1 z.2 * convolutionKernel z.1.1 z.2 z.1.2) :=
    (hφ.comp (measurable_fst.fst.prodMk measurable_snd)).mul hK
  have h := hf.stronglyMeasurable.integral_prod_right' (ν := volume)
  have e (z : ℝ≥0 × SpaceTime) :
      (∫ x, φ z.1 x * convolutionKernel z.1 x z.2) = testedHeatKernel (φ z.1) z.1 z.2 :=
    integral_mul_convolutionKernel_eq_testedHeatKernel (φ z.1) z.1 z.2
  change StronglyMeasurable (fun z : ℝ≥0 × SpaceTime =>
    ∫ x, φ z.1 x * convolutionKernel z.1 x z.2) at h
  simp_rw [e] at h
  exact h.measurable

/-- Temporal Fubini for moving heat tests. A deterministic restart
identity can determine the averaged integrand by its pointwise formula. -/
theorem WhiteNoise.integral_walshMovingTestedHeat (W : WhiteNoise F)
    (φ : ℝ≥0 → ℝ → ℝ) (hφ : Continuous (fun p : ℝ≥0 × ℝ => φ p.1 p.2))
    {D : ℝ → ℝ} (hD : Integrable D) (hφD : ∀ t x, |φ t x| ≤ D x)
    {B : ℝ} (hB : ∀ t x, |φ t x| ≤ B)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    {M : ℝ} (hM : 0 ≤ M) (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    {a b : ℝ} (hab : a ≤ b) (g : PredictableL2 F)
    (hg : g.val = fun z => (∫ s in a..b, testedHeatKernel (φ s.toNNReal) s.toNNReal z.2) * c z) :
    let hφC (t : ℝ≥0) : Continuous (φ t) :=
      hφ.comp (continuous_const.prodMk continuous_id)
    let hφI (t : ℝ≥0) : Integrable (φ t) := hD.mono'
      (hφC t).aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hφD t x))
    W.walshIntegral.integral g = ∫ s in a..b, W.walshIntegral.integral
      (PredictableL2.ofTestedHeat (φ s.toNNReal) (hφC _).measurable (hφI _) (hB _) s.toNNReal c hc hi hb) := by
  intro hφC hφI
  let G (t : ℝ) := PredictableL2.ofTestedHeat (φ t.toNNReal) (hφC _).measurable
    (hφI _) (hB _) t.toNNReal c hc hi hb
  have hG : Continuous (fun s => W.walshDomainElement (G s)) := by
    apply W.walshLinearIsometry.isometry.comp_continuous_iff.mp
    simpa only [Function.comp_def, W.walshLinearIsometry_domainElement] using
      (W.continuous_walshMovingTestedHeat φ hφ hD hφD hB c hc hM hi hb).comp continuous_real_toNNReal
  let ν := volume.restrict (Ioc a b)
  have hGI : Integrable (fun s => W.walshDomainElement (G s)) ν :=
    (hG.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  let f (z : ℝ × (Ω × SpaceTime)) := testedHeatKernel (φ z.1.toNNReal) z.1.toNNReal z.2.2 * c z.2
  have hf : Measurable f :=
    ((measurable_movingTestedHeatKernel hφ.measurable).comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd.snd)).mul
      ((hc.mono F.predictable_le le_rfl).comp measurable_snd)
  have he : g.val = fun z => ∫ s, f (s, z) ∂ν := by
    rw [hg]
    funext z
    rw [intervalIntegral.integral_of_le hab, ← integral_mul_const]
  rw [intervalIntegral.integral_of_le hab]
  exact W.walshIntegral_parameter_integral G hGI f hf.aestronglyMeasurable
    (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) g he

end SBM
