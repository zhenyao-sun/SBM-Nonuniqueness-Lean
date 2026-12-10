import SBM.WalshEvenSimpleSlabs
import SBM.WalshPredictableTwelfthDensity

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : StochasticBasis Ω P}

open private trimRectangleStop elementarySum_trim_window from SBM.WalshBoundedWindowTwelfthDensity
open private twelfthWindow twelfthCut twelfthCut_support twelfthCut_bound
  twelfthCut_error_enorm_le ae_noise_positive_time eventually_mem_twelfthCutSet
  twelfthCutSet from SBM.WalshPredictableTwelfthDensity

private theorem ae_sections_of_ae_product {Q : Ω × SpaceTime → Prop}
    (h : ∀ᵐ z ∂noiseProductMeasure P, Q z) : ∀ᵐ z ∂intensity, ∀ᵐ ω ∂P, Q (ω, z) := by
  have he : ∀ᵐ z ∂(intensity.prod P).map Prod.swap, Q z := by
    rw [Measure.prod_swap]
    exact h
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable he)

/-- Dominated convergence in the mixed energy from pointwise convergence
on the product space. The dominating function needs finite mixed energy. -/
theorem tendsto_walshMixedEnergy_of_dominated_zero {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hpTop : p ≠ ⊤)
    {g : ℕ → Ω × SpaceTime → ℝ} {G : Ω × SpaceTime → ℝ}
    (hg : ∀ n, Measurable (g n)) (hG : Measurable G) (hfin : walshMixedEnergy p P G ≠ ⊤)
    (hbound : ∀ n, ∀ᵐ z ∂noiseProductMeasure P, ‖g n z‖ₑ ≤ ‖G z‖ₑ)
    (hlim : ∀ᵐ z ∂noiseProductMeasure P, Tendsto (fun n ↦ g n z) atTop (𝓝 0)) :
    Tendsto (fun n ↦ walshMixedEnergy p P (g n)) atTop (𝓝 0) := by
  let M (z : SpaceTime) := eLpNorm (fun ω ↦ G (ω, z)) p P
  let E (n : ℕ) (z : SpaceTime) := eLpNorm (fun ω ↦ g n (ω, z)) p P
  have hM : Measurable M := measurable_walshMixedSection hp₀ hpTop hG
  have hE (n : ℕ) : Measurable (E n) := measurable_walshMixedSection hp₀ hpTop (hg n)
  have hMfin : ∀ᵐ z ∂intensity, M z < ⊤ := by
    refine (ae_lt_top (μ := intensity) (hM.pow_const (2 : ℕ)) hfin).mono fun z hz ↦ ?_
    change M z ^ (2 : ℕ) < ⊤ at hz
    exact lt_top_iff_ne_top.mpr fun he ↦ by simp [he] at hz
  have hb (n : ℕ) : ∀ᵐ z ∂intensity, E n z ^ 2 ≤ M z ^ 2 := by
    filter_upwards [ae_sections_of_ae_product (hbound n)] with z hz
    exact pow_le_pow_left' (eLpNorm_mono_enorm_ae hz) 2
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp₀ hpTop
  have hElim : ∀ᵐ z ∂intensity, Tendsto (fun n ↦ E n z ^ (2 : ℕ)) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr (fun n ↦ ae_sections_of_ae_product (hbound n)),
      ae_sections_of_ae_product hlim, hMfin] with z hbz hlz hMz
    let A (ω : Ω) := ‖G (ω, z)‖ₑ ^ p.toReal
    let J (n : ℕ) (ω : Ω) := ‖g n (ω, z)‖ₑ ^ p.toReal
    have hsec : Measurable (fun ω : Ω ↦ (ω, z)) := measurable_id.prodMk measurable_const
    have hm (n : ℕ) : Measurable (J n) := ((hg n).comp hsec).enorm.pow_const _
    have hA : (∫⁻ ω, A ω ∂P) ≠ ⊤ :=
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp₀ hpTop hMz).ne
    have hbA (n : ℕ) : J n ≤ᵐ[P] A := (hbz n).mono fun ω hω ↦
      ENNReal.rpow_le_rpow hω hp.le
    have hJ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ J n ω) atTop (𝓝 0) := by
      filter_upwards [hlz] with ω hω
      have h := (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp
        (continuous_enorm.continuousAt.tendsto.comp hω)
      simpa only [Function.comp_apply, J, enorm_zero, ENNReal.zero_rpow_of_pos hp] using h
    have ht : Tendsto (fun n ↦ ∫⁻ ω, J n ω ∂P) atTop (𝓝 0) := by
      simpa only [lintegral_zero] using
        tendsto_lintegral_of_dominated_convergence (f := fun _ ↦ 0) A hm hbA hA hJ
    have hnorm : Tendsto (fun n ↦ E n z) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp ht
      simpa only [Function.comp_apply, E, eLpNorm_eq_lintegral_rpow_enorm hp₀ hpTop,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp), J] using h
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using ENNReal.Tendsto.pow (n := 2) hnorm
  simpa only [walshMixedEnergy, lintegral_zero] using
    tendsto_lintegral_of_dominated_convergence (μ := intensity) (f := fun _ ↦ 0)
      (fun z ↦ M z ^ (2 : ℕ)) (fun n ↦ (hE n).pow_const _) hb hfin hElim

private theorem mixedEnergy_constant_window_lt_top {p : ℝ≥0∞} (p₀ : p ≠ 0)
    {K : Set SpaceTime} (hK : MeasurableSet K) (hKf : intensity K ≠ ⊤) (b : ℝ) :
    walshMixedEnergy p P (fun z ↦ K.indicator (fun _ ↦ b) z.2) ≠ ⊤ := by
  have he (z : SpaceTime) :
      eLpNorm (fun _ : Ω ↦ K.indicator (fun _ ↦ b) z) p P ^ (2 : ℕ) =
        K.indicator (fun _ ↦ ‖b‖ₑ ^ (2 : ℕ)) z := by
    by_cases hz : z ∈ K
    · simp only [indicator_of_mem hz, eLpNorm_const _ p₀ (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow, mul_one]
    · simp [indicator_of_notMem hz]
  unfold walshMixedEnergy
  simp_rw [he, lintegral_indicator_const hK]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (enorm_lt_top (x := b)).ne) hKf

/-- The chronological simple slabs are dense at every finite positive
mixed exponent for bounded predictable inputs supported in a finite window. -/
theorem WhiteNoise.exists_chronological_mixed_approximation_window
    (W : WhiteNoise F) {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpTop : p ≠ ⊤)
    (g : PredictableL2 F) {T : ℝ} (hT : 0 ≤ T)
    {B : Set ℝ} (hB : MeasurableSet B) (hBf : volume B < ∞)
    (hzero : ∀ ω z, z ∉ Ioc (0 : ℝ) T ×ˢ B → g.val (ω, z) = 0)
    {b : ℝ} (hb : 0 ≤ b) (hbound : ∀ᵐ z ∂noiseProductMeasure P, |g.val z| ≤ b) :
    ∃ U : ℕ → TwelfthChronologicalApproximation F,
      Tendsto (fun n ↦ walshMixedEnergy p P ((U n).toPredictableL2.val - g.val)) atTop (𝓝 0) := by
  classical
  let K := Ioc (0 : ℝ) T ×ˢ B
  have hK : MeasurableSet K := measurableSet_Ioc.prod hB
  have hKf : intensity K ≠ ⊤ :=
    (Rectangle.intensity_region_lt_top ⟨0, T, le_rfl, hT, B, hB, hBf⟩).ne
  obtain ⟨l, hl⟩ := W.exists_elementary_input_tendsto_two g
  let f (n : ℕ) (z : Ω × SpaceTime) : ℝ :=
    ∑ i ∈ (l n).support, l n i * (i.event ×ˢ i.rectangle.region).indicator (fun _ ↦ 1) z
  have hfm (n : ℕ) : Measurable (f n) := Finset.measurable_sum _ fun i _ ↦
    (measurable_const.indicator ((F.filtration.le _ _ i.event_past).prod
      i.rectangle.measurableSet_region)).const_mul (l n i)
  have hgm := g.predictable.mono F.predictable_le le_rfl
  have hμ := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (fun n ↦ (hfm n).aestronglyMeasurable) hgm.aestronglyMeasurable hl
  obtain ⟨q, _, hq⟩ := hμ.exists_seq_tendsto_ae
  have hU (n : ℕ) : ∃ u : TwelfthChronologicalApproximation F, ∀ ω z,
      u.toPredictableL2.val (ω, z) = K.indicator (fun _ ↦ walshAmplitudeClip b (f n (ω, z))) z := by
    obtain ⟨u, hu⟩ := exists_twelfthChronologicalApproximation_of_elementary_clip
      (fun i : ↥(l n).support ↦ trimRectangleStop T i.val.rectangle)
      (fun i ↦ i.val.event) (fun i ↦ i.val.event_past) (fun i ↦ l n i)
      B hB hBf hb
    refine ⟨u, fun ω z ↦ (hu ω z).trans ?_⟩
    rw [elementarySum_trim_window (fun i : ↥(l n).support ↦ i.val.rectangle)
      (fun i ↦ i.val.event) (fun i ↦ l n i) T B b hb ω z]
    unfold f
    have he := (l n).support.sum_coe_sort (fun i ↦ l n i *
      (i.event ×ˢ i.rectangle.region).indicator (fun _ ↦ (1 : ℝ)) (ω, z))
    exact congrArg (fun x ↦ K.indicator (fun _ ↦ walshAmplitudeClip b x) z) he
  choose U hU using hU
  let G (z : Ω × SpaceTime) := K.indicator (fun _ ↦ 2 * b) z.2
  refine ⟨U ∘ q, tendsto_walshMixedEnergy_of_dominated_zero hp₀ hpTop
    (fun n ↦ ((U (q n)).toPredictableL2.predictable.mono F.predictable_le le_rfl).sub hgm)
    ((measurable_const.indicator hK).comp measurable_snd)
    (mixedEnergy_constant_window_lt_top hp₀ hK hKf (2 * b)) ?_ ?_⟩
  · intro n
    filter_upwards [hbound] with z hz
    rcases z with ⟨ω, z⟩
    change ‖(U (q n)).toPredictableL2.val (ω, z) - g.val (ω, z)‖ₑ ≤ ‖G (ω, z)‖ₑ
    rw [hU]
    by_cases hk : z ∈ K
    · simp only [G, indicator_of_mem hk, ← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2 * b by positivity)]
      exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans
        (by linarith [abs_walshAmplitudeClip_le hb (f (q n) (ω, z))]))
    · simp [G, indicator_of_notMem hk, hzero ω z hk]
  · filter_upwards [hbound, hq] with z hbz hz
    rcases z with ⟨ω, z⟩
    change Tendsto (fun n ↦ (U (q n)).toPredictableL2.val (ω, z) - g.val (ω, z)) atTop (𝓝 0)
    simp_rw [hU]
    by_cases hk : z ∈ K
    · simp only [indicator_of_mem hk]
      have he := (continuous_walshAmplitudeClip b).continuousAt.tendsto.comp hz
      simpa only [Function.comp_apply, walshAmplitudeClip_eq_self hbz, sub_self] using
        he.sub (tendsto_const_nhds (x := g.val (ω, z)))
    · simp [indicator_of_notMem hk, hzero ω z hk]

/-- Every predictable integrand of finite mixed energy at a finite even
order satisfies the Walsh moment estimate at that order. -/
theorem WhiteNoise.walshIntegral_memLp_even_of_mixed (W : WhiteNoise F)
    {m : ℕ} (hm : 0 < m) (g : PredictableL2 F)
    (hfin : walshMixedEnergy ((2 * m : ℕ) : ℝ≥0∞) P g.val ≠ ⊤) :
    MemLp (W.walshIntegral.integral g : Ω → ℝ) ((2 * m : ℕ) : ℝ≥0∞) P ∧
      eLpNorm (W.walshIntegral.integral g : Ω → ℝ) ((2 * m : ℕ) : ℝ≥0∞) P ^ 2 ≤
        ENNReal.ofReal (gaussianEvenStepConstant m) * walshMixedEnergy ((2 * m : ℕ) : ℝ≥0∞) P g.val := by
  let p : ℝ≥0∞ := (2 * m : ℕ)
  have hp : 2 ≤ p := by
    change ((2 : ℕ) : ℝ≥0∞) ≤ ((2 * m : ℕ) : ℝ≥0∞)
    exact_mod_cast (show 2 ≤ 2 * m by omega)
  have hp₀ : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
  have hpTop : p ≠ ⊤ := ENNReal.natCast_ne_top _
  have hg := g.predictable.mono F.predictable_le le_rfl
  have hc (n : ℕ) := (twelfthCut g n).predictable.mono F.predictable_le le_rfl
  have hcut : Tendsto (fun n ↦ walshMixedEnergy p P ((twelfthCut g n).val - g.val)) atTop (𝓝 0) := by
    refine tendsto_walshMixedEnergy_of_dominated_zero hp₀ hpTop (fun n ↦ (hc n).sub hg) hg hfin
      (fun n ↦ ae_of_all _ (twelfthCut_error_enorm_le g n)) ?_
    have hae : ∀ᵐ z ∂noiseProductMeasure P, 0 < z.2.1 := by
      have htime : MeasurableSet {z : Ω × SpaceTime | 0 < z.2.1} :=
        (measurable_fst.comp measurable_snd) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
      exact (Measure.ae_prod_iff_ae_ae htime).mpr (ae_of_all _ fun _ ↦ ae_noise_positive_time)
    filter_upwards [hae] with z hz
    obtain ⟨ω, z⟩ := z
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_twelfthCutSet g ω z hz] with n hn
    exact (sub_eq_zero.mpr (indicator_of_mem hn _)).symm
  refine W.walshIntegral.memLp_of_mixed_approximation hp hpTop ENNReal.ofReal_ne_top
    g (twelfthCut g) hfin hcut fun n ↦ ?_
  have hfin' : walshMixedEnergy p P (twelfthCut g n).val ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun z ↦ pow_le_pow_left' ?_ 2)
    apply eLpNorm_mono
    intro ω
    exact norm_indicator_le_norm_self _ _
  obtain ⟨U, hU⟩ := W.exists_chronological_mixed_approximation_window hp₀ hpTop (twelfthCut g n)
    (show (0 : ℝ) ≤ n by positivity) measurableSet_Icc (twelfthWindow n).finite_spatial
    (twelfthCut_support g n) (show (0 : ℝ) ≤ n by positivity) (twelfthCut_bound g n)
  exact (W.walshIntegral.memLp_even_of_chronological_approximation hm _ U hfin' hU).2

end SBM
