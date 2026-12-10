import SBM.WalshSemigroup
import SBM.Duhamel
import SBM.RegularizedMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

theorem WhiteNoise.walshProcess_full_when_supported (W : WhiteNoise F)
    (h : PredictableL2 F) (t : ℝ) (ht : ∀ z ∉ timeCut Ω t, h.val z = 0) :
    W.walshProcess h t =ᵐ[P] (W.walshIntegral.integral h : Ω → ℝ) := by
  have heq : (h.restrictTime t).val = h.val := by
    ext z
    change (timeCut Ω t).indicator h.val z = _
    by_cases hz : z ∈ timeCut Ω t
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz, ht z hz]
  have hW : W.walshIntegral.integral (h.restrictTime t) = W.walshIntegral.integral h := by
    simpa only [one_smul, zero_smul, add_zero] using
      W.walshIntegral.linear 1 0 h h (h.restrictTime t) (ae_of_all _ fun z => by simp [heq])
  simpa only [hW] using W.walshProcess_ae_eq h t

private theorem ae_time_ne (s : ℝ) : ∀ᵐ z ∂noiseProductMeasure P, z.2.1 ≠ s := by
  rw [ae_iff]
  have hset : {z : Ω × SpaceTime | ¬z.2.1 ≠ s} =
      univ ×ˢ ({s} ×ˢ (univ : Set ℝ)) := by
    ext z
    simp [mem_prod]
  rw [hset, noiseProductMeasure, Measure.prod_prod, intensity_eq_prod, Measure.prod_prod,
    measure_univ, one_mul, Measure.restrict_apply (measurableSet_singleton s)]
  have hz : (volume : Measure ℝ) ({s} ∩ Ioi 0) = 0 :=
    measure_mono_null inter_subset_left (measure_singleton s)
  rw [hz, zero_mul]

set_option maxHeartbeats 650000 in
/-- For a field satisfying the unforced mild equation, the exact
conditional mean is heat flow from the observed field. This follows
from the supplied Walsh noise and the mild identity on the original
filtration. -/
private theorem WhiteNoise.unforced_mild_heat_restart_and_condExp (W : WhiteNoise F)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable c) {M : ℝ}
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hmild : ∀ r > 0, r ≤ t → ∀ y, ∃ g : PredictableL2 F,
      (∀ z, g.val z = convolutionKernel r y z.2 * c z) ∧
      ∀ᵐ ω ∂P, u ω r y = heatFlow f r y + W.walshIntegral.integral g ω)
    (x : ℝ) :
    (P[(fun ω => u ω t x) | F.filtration s] =ᵐ[P]
      fun ω => heatFlow (u ω s) (t - s) x) ∧
    ∃ h : PredictableL2 F, (∀ z, h.val z = convolutionKernel t x z.2 * c z) ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow (u ω s) (t - s) x +
        (W.walshProcess h t ω - W.walshProcess h s ω) := by
  classical
  have ht := hs.trans hst
  choose g hg he using hmild s hs hst.le
  obtain ⟨h, hh, hEq⟩ := hmild t ht le_rfl x
  let w (y : ℝ) := heatKernel (t - s) (x - y)
  have hw : Continuous w := (continuous_heatKernel (sub_pos.mpr hst)).comp
    (continuous_const.sub continuous_id)
  let D (y : ℝ) := w y • W.walshIntegral.integral (g y)
  let fRep (z : ℝ × Ω) := w z.1 * (u z.2 s z.1 - heatFlow f s z.1)
  have hD : Integrable D := W.integrable_weight_smul_walshConvolution c hc hi hb hs.le hw
    (integrable_heatKernel_sub (sub_pos.mpr hst) x) g hg
  have hfu : Measurable (fun z : ℝ × Ω => u z.2 s z.1) := hu.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hheat : Measurable (heatFlow f s) :=
    (measurable_heatFlow_pair hf).comp (measurable_const.prodMk measurable_id)
  have hfm : Measurable fRep := (hw.measurable.comp measurable_fst).mul
    (hfu.sub (hheat.comp measurable_fst))
  have hRep : ∀ᵐ y ∂(volume : Measure ℝ), (D y : Ω → ℝ) =ᵐ[P] fun ω => fRep (y, ω) := by
    apply ae_of_all
    intro y
    filter_upwards [Lp.coeFn_smul (w y) (W.walshIntegral.integral (g y)), he y] with ω h₁ h₂
    simp [D, h₁, fRep, h₂, Pi.smul_apply, smul_eq_mul]
  have hI := integrable_of_lpTwo_representatives D hD fRep hfm.aestronglyMeasurable hRep
  have hEval := coeFn_lpTwo_integral_of_representatives D hD fRep hfm.aestronglyMeasurable hRep
  have hdet : Integrable (fun y => w y * heatFlow f s y) := by
    have hBb : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0)
    apply ((integrable_heatKernel_sub (sub_pos.mpr hst) x).abs.mul_const B).mono'
      (hw.measurable.mul hheat).aestronglyMeasurable
    exact ae_of_all _ fun y => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_heatFlow_le hf hB s y
  let S : Set (Ω × SpaceTime) := {z | 0 < z.2.1 ∧ z.2.1 < s}
  have hS : MeasurableSet[F.predictable] S := by
    convert F.predictable_spaceTime (B := Iio s ×ˢ (univ : Set ℝ))
      (measurableSet_Iio.prod MeasurableSet.univ) using 1
    ext z
    simp [S]
  have hsemigroup : W.walshIntegral.integral (h.restrict S hS) = ∫ y, D y :=
    W.integral_heatKernel_smul_walshConvolution c hc hi hb hs.le hst x g hg h hh
  have hcut : (h.restrictTime s).val =ᵐ[noiseProductMeasure P] (h.restrict S hS).val := by
    filter_upwards [ae_time_ne (P := P) s] with z hz
    change (timeCut Ω s).indicator h.val z = S.indicator h.val z
    have hz' : z ∈ timeCut Ω s ↔ z ∈ S := by
      simp only [timeCut, S, mem_prod, mem_univ, true_and, and_true, mem_Ioc, mem_setOf_eq]
      exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne h hz, le_of_lt⟩
    by_cases hp : z ∈ S
    · rw [indicator_of_mem (hz'.mpr hp), indicator_of_mem hp]
    · rw [indicator_of_notMem (mt hz'.mp hp), indicator_of_notMem hp]
  have hcutI : W.walshIntegral.integral (h.restrictTime s) = W.walshIntegral.integral (h.restrict S hS) := by
    simpa only [one_smul, zero_smul, add_zero] using
      W.walshIntegral.linear 1 0 (h.restrict S hS) (h.restrict S hS) (h.restrictTime s)
        (hcut.mono fun _ h => by simp [h])
  have hPast : W.walshProcess h s =ᵐ[P] ((∫ y, D y : Lp ℝ 2 P) : Ω → ℝ) := by
    have he := W.walshProcess_ae_eq h s
    rwa [hcutI, hsemigroup] at he
  have hTerm := W.walshProcess_full_when_supported h t (fun z hz => by
    rw [hh, convolutionKernel, if_neg, zero_mul]
    exact fun hp => hz ⟨mem_univ _, ⟨hp.1, hp.2.le⟩, mem_univ _⟩)
  let Z := fun ω => W.walshProcess h t ω
  have H₀ : (fun ω => u ω t x) =ᵐ[P] (fun _ => heatFlow f t x) + Z := by
    filter_upwards [hEq, hTerm] with ω hω hZ
    simp [hω, Z, hZ]
  have hHeat : (fun ω => heatFlow (u ω s) (t - s) x) =ᵐ[P]
      fun ω => heatFlow f t x + W.walshProcess h s ω := by
    filter_upwards [hPast.trans hEval, hI.prod_left_ae] with ω hPastω hIω
    rw [hPastω]
    have hU : Integrable (fun y => w y * u ω s y) := by
      apply (hIω.add hdet).congr
      exact ae_of_all _ fun y => by change w y * (u ω s y - heatFlow f s y) + w y * heatFlow f s y = _; ring
    have hdetEq : (∫ y, w y * heatFlow f s y) = heatFlow f t x := by
      calc
        _ = heatFlow (heatFlow f s) (t - s) x := by simp [heatFlow, w, sub_pos.mpr hst]
        _ = _ := (heatFlow_semigroup hf hB (sub_nonneg.mpr hst.le) hs.le x).trans (by rw [sub_add_cancel])
    rw [show (∫ y, fRep (y, ω)) = ∫ y, w y * u ω s y - w y * heatFlow f s y from by simp [fRep, mul_sub],
      integral_sub hU hdet, hdetEq]
    have hprop : heatFlow (u ω s) (t - s) x = ∫ y, w y * u ω s y := by
      simp only [heatFlow, if_pos (sub_pos.mpr hst), w]
    rw [hprop]
    ring
  refine ⟨?_, ⟨h, hh, ?_⟩⟩
  · have hPc := (condExp_congr_ae H₀).trans (condExp_add
      (integrable_const (heatFlow f t x)) ((W.walshProcess_martingale h).integrable t) (F.filtration s))
    have hCs := (W.walshProcess_martingale h).condExp_ae_eq hst.le
    filter_upwards [hPc, hCs, hHeat] with ω hPcω hCsω hHeatω
    rw [hPcω, Pi.add_apply, condExp_const (F.filtration.le s), hCsω, hHeatω]
  · filter_upwards [H₀, hHeat] with ω hω hH
    change u ω t x = heatFlow f t x + W.walshProcess h t ω at hω
    rw [hω, hH]
    ring

/-- The unforced mild identity restarts at a positive deterministic
time with the exact increment of the original Walsh convolution. -/
theorem WhiteNoise.exists_unforced_mild_heat_restart (W : WhiteNoise F)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable c) {M : ℝ}
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hmild : ∀ r > 0, r ≤ t → ∀ y, ∃ g : PredictableL2 F,
      (∀ z, g.val z = convolutionKernel r y z.2 * c z) ∧
      ∀ᵐ ω ∂P, u ω r y = heatFlow f r y + W.walshIntegral.integral g ω)
    (x : ℝ) :
    ∃ h : PredictableL2 F, (∀ z, h.val z = convolutionKernel t x z.2 * c z) ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow (u ω s) (t - s) x +
        (W.walshProcess h t ω - W.walshProcess h s ω) :=
  (W.unforced_mild_heat_restart_and_condExp c hc hi hb hf hB u hu hs hst hmild x).2

/-- The conditional mean of the unforced field is heat flow from the
random positive-time observation, on the original filtration. -/
theorem WhiteNoise.condExp_unforced_mild_heatFlow (W : WhiteNoise F)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable c) {M : ℝ}
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hmild : ∀ r > 0, r ≤ t → ∀ y, ∃ g : PredictableL2 F,
      (∀ z, g.val z = convolutionKernel r y z.2 * c z) ∧
      ∀ᵐ ω ∂P, u ω r y = heatFlow f r y + W.walshIntegral.integral g ω)
    (x : ℝ) :
    P[(fun ω => u ω t x) | F.filtration s] =ᵐ[P]
      fun ω => heatFlow (u ω s) (t - s) x :=
  (W.unforced_mild_heat_restart_and_condExp c hc hi hb hf hB u hu hs hst hmild x).1

/-- The heat conditional mean for the free part of a regularized
equation. Its coefficient may depend on another adapted field, such as
the full solution including a predictable source. -/
private theorem WhiteNoise.regularized_noisePart_restart_and_condExp (W : WhiteNoise F)
    {η : ℝ} (hη : 0 ≤ η)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (v : Field Ω) (hv : Measurable (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ p : SpaceTime, p.1 ≤ t →
      Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ r > 0, r ≤ t → ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η v r y ∧
      ∀ᵐ ω ∂P, u ω r y = heatFlow f r y + W.walshIntegral.integral g ω)
    (x : ℝ) :
    (P[(fun ω => u ω t x) | F.filtration s] =ᵐ[P] fun ω => heatFlow (u ω s) (t - s) x) ∧
    ∃ h : PredictableL2 F, h.val = regularizedConvolutionIntegrand η v t x ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow (u ω s) (t - s) x +
        (W.walshProcess h t ω - W.walshProcess h s ω) := by
  let c (z : Ω × SpaceTime) :=
    if z.2.1 ≤ t then regularizedCoeff η (v z.1 z.2.1 z.2.2) else 0
  have hσ : Measurable (regularizedCoeff η) := by unfold regularizedCoeff; fun_prop
  have hc : Measurable c :=
    (hσ.comp hv).ite (measurable_fst.comp measurable_snd measurableSet_Iic) measurable_const
  have hpoint (z : ℝ) : regularizedCoeff η z ^ 2 ≤ 1 + z ^ 2 := by
    refine (regularizedCoeff_sq_le_abs hη z).trans ?_
    nlinarith only [sq_nonneg (|z| - 1), sq_abs z]
  have hI (p : SpaceTime) : Integrable (fun ω => c (ω, p) ^ 2) P ∧
      (∫ ω, c (ω, p) ^ 2 ∂P) ≤ 1 + M := by
    by_cases hp : p.1 ≤ t
    · have ⟨hi, hb⟩ := hU p hp
      have hdom := (integrable_const (1 : ℝ)).add hi
      have hm : Measurable (fun ω => c (ω, p) ^ 2) :=
        (hc.comp measurable_prodMk_right).pow_const _
      have hle (ω : Ω) : c (ω, p) ^ 2 ≤ 1 + v ω p.1 p.2 ^ 2 := by
        simpa only [c, if_pos hp] using hpoint (v ω p.1 p.2)
      have hi' := hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hle ω)
      refine ⟨hi', (integral_mono hi' hdom hle).trans ?_⟩
      change (∫ ω, (1 : ℝ) + v ω p.1 p.2 ^ 2 ∂P) ≤ 1 + M
      rw [integral_add (integrable_const _) hi, integral_const, measureReal_univ_eq_one, one_smul]
      exact add_le_add_left hb _
    · simp [c, hp, add_nonneg zero_le_one hM]
  have hMild (r : ℝ) (hr : 0 < r) (hrt : r ≤ t) (y : ℝ) :
      ∃ g : PredictableL2 F, (∀ z, g.val z = convolutionKernel r y z.2 * c z) ∧
        ∀ᵐ ω ∂P, u ω r y = heatFlow f r y + W.walshIntegral.integral g ω := by

    obtain ⟨g, hg, he⟩ := hmild r hr hrt y
    refine ⟨g, ?_, he⟩
    intro z
    rw [hg]
    by_cases h : 0 < z.2.1 ∧ z.2.1 < r
    · simp only [regularizedConvolutionIntegrand, c, if_pos (h.2.le.trans hrt)]
    · simp [regularizedConvolutionIntegrand, convolutionKernel, h]
  obtain ⟨hCE, h, hh, he⟩ := W.unforced_mild_heat_restart_and_condExp c hc
    (fun p => (hI p).1) (fun p => (hI p).2) hf hB u hu hs hst hMild x
  refine ⟨hCE, h, ?_, he⟩
  funext z
  rw [hh]
  by_cases hzt : 0 < z.2.1 ∧ z.2.1 < t
  · simp only [regularizedConvolutionIntegrand, c, if_pos hzt.2.le]
  · simp [regularizedConvolutionIntegrand, convolutionKernel, hzt]

/-- The regularized free-part restart identifies the actual
convolution integrand on the original Walsh noise. -/
theorem WhiteNoise.exists_regularized_noisePart_heat_restart (W : WhiteNoise F)
    {η : ℝ} (hη : 0 ≤ η)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (v : Field Ω) (hv : Measurable (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ p : SpaceTime, p.1 ≤ t →
      Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ r > 0, r ≤ t → ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η v r y ∧
      ∀ᵐ ω ∂P, u ω r y = heatFlow f r y + W.walshIntegral.integral g ω)
    (x : ℝ) :
    ∃ h : PredictableL2 F, h.val = regularizedConvolutionIntegrand η v t x ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow (u ω s) (t - s) x +
        (W.walshProcess h t ω - W.walshProcess h s ω) :=
  (W.regularized_noisePart_restart_and_condExp hη hf hB u hu v hv hs hst hM hU hmild x).2

/-- The conditional heat-flow mean of the free part coupled to the
given regularized field in the Walsh coefficient. -/
theorem WhiteNoise.condExp_regularized_noisePart_heatFlow (W : WhiteNoise F)
    {η : ℝ} (hη : 0 ≤ η)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (v : Field Ω) (hv : Measurable (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ p : SpaceTime, p.1 ≤ t →
      Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ r > 0, r ≤ t → ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η v r y ∧
      ∀ᵐ ω ∂P, u ω r y = heatFlow f r y + W.walshIntegral.integral g ω)
    (x : ℝ) :
    P[(fun ω => u ω t x) | F.filtration s] =ᵐ[P] fun ω => heatFlow (u ω s) (t - s) x :=
  (W.regularized_noisePart_restart_and_condExp hη hf hB u hu v hv hs hst hM hU hmild x).1

/-- The conditional heat-flow mean for the regularized unforced equation. -/
theorem WhiteNoise.condExp_regularized_mild_heatFlow (W : WhiteNoise F)
    {η : ℝ} (hη : 0 ≤ η)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ p : SpaceTime, p.1 ≤ t →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ r > 0, r ≤ t → ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u r y ∧
      ∀ᵐ ω ∂P, u ω r y = heatFlow f r y + W.walshIntegral.integral g ω)
    (x : ℝ) :
    P[(fun ω => u ω t x) | F.filtration s] =ᵐ[P] fun ω => heatFlow (u ω s) (t - s) x :=
  W.condExp_regularized_noisePart_heatFlow hη hf hB u hu u hu hs hst hM hU hmild x

end SBM
