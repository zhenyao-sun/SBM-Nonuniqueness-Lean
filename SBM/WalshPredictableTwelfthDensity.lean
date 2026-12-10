import SBM.WalshBoundedWindowTwelfthDensity

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : StochasticBasis Ω P}

private noncomputable def twelfthWindow (n : ℕ) : Rectangle where
  start := 0
  stop := n
  nonneg_start := le_rfl
  start_le_stop := by positivity
  spatial := Icc (-(n : ℝ)) n
  measurable_spatial := measurableSet_Icc
  finite_spatial := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

private def twelfthCutSet (g : PredictableL2 F) (n : ℕ) : Set (Ω × SpaceTime) :=
  ((Set.univ : Set Ω) ×ˢ (twelfthWindow n).region) ∩ {z | |g.val z| ≤ (n : ℝ)}

omit [IsProbabilityMeasure P] in
omit [IsProbabilityMeasure P] in
private theorem measurableSet_twelfthCutSet (g : PredictableL2 F) (n : ℕ) :
    MeasurableSet[F.predictable] (twelfthCutSet g n) := by
  apply MeasurableSet.inter
  · exact MeasurableSpace.measurableSet_generateFrom
      (Or.inl ⟨twelfthWindow n, univ, MeasurableSet.univ, rfl⟩)
  · letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
    have h : Measurable (fun z ↦ |g.val z|) := continuous_abs.measurable.comp g.predictable
    exact measurableSet_le h measurable_const

private noncomputable def twelfthCut (g : PredictableL2 F) (n : ℕ) : PredictableL2 F where
  val := (twelfthCutSet g n).indicator g.val
  predictable := g.predictable.indicator (measurableSet_twelfthCutSet g n)
  squareIntegrable := g.squareIntegrable.indicator (F.predictable_le _ (measurableSet_twelfthCutSet g n))

omit [IsProbabilityMeasure P] in
private theorem twelfthCut_error_enorm_le (g : PredictableL2 F) (n : ℕ) (z : Ω × SpaceTime) :
    ‖(twelfthCut g n).val z - g.val z‖ₑ ≤ ‖g.val z‖ₑ := by
  by_cases hz : z ∈ twelfthCutSet g n <;> simp [twelfthCut, Set.indicator, hz]

private theorem ae_noise_positive_time : ∀ᵐ z ∂intensity, 0 < z.1 := by
  unfold intensity
  exact ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ) |>.mono fun z hz ↦ hz.1

omit [IsProbabilityMeasure P] in
private theorem eventually_mem_twelfthCutSet (g : PredictableL2 F) (ω : Ω) (z : SpaceTime)
    (ht : 0 < z.1) : ∀ᶠ n in atTop, (ω, z) ∈ twelfthCutSet g n := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max z.1 (max |z.2| |g.val (ω, z)|))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : max z.1 (max |z.2| |g.val (ω, z)|) ≤ (n : ℝ) :=
    hN.trans (by exact_mod_cast hn)
  rcases max_le_iff.mp hle with ⟨htn, h⟩
  rcases max_le_iff.mp h with ⟨hzn, hgn⟩
  exact ⟨⟨mem_univ _, ⟨ht, htn⟩, abs_le.mp hzn⟩, hgn⟩

omit [IsProbabilityMeasure P] in
private theorem tendsto_twelfthCut_section (g : PredictableL2 F) (z : SpaceTime)
    (ht : 0 < z.1) (hz : eLpNorm (fun ω ↦ g.val (ω, z)) 12 P < ∞) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ (twelfthCut g n).val (ω, z) - g.val (ω, z)) 12 P)
      atTop (𝓝 0) := by
  let E (n : ℕ) (ω : Ω) := (twelfthCut g n).val (ω, z) - g.val (ω, z)
  let A (ω : Ω) := ‖g.val (ω, z)‖ₑ ^ (12 : ℝ)
  let J (n : ℕ) (ω : Ω) := ‖E n ω‖ₑ ^ (12 : ℝ)
  have hg := g.predictable.mono F.predictable_le le_rfl
  have hgN (n : ℕ) := (twelfthCut g n).predictable.mono F.predictable_le le_rfl
  have hsection : Measurable (fun ω : Ω ↦ (ω, z)) := measurable_id.prodMk measurable_const
  have hm (n : ℕ) : Measurable (J n) :=
    (((hgN n).sub hg).comp hsection).enorm.pow_const _
  have hA : (∫⁻ ω, A ω ∂P) ≠ ∞ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (12 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hz
    simpa only [A, ENNReal.toReal_ofNat] using h.ne
  have hbound (n : ℕ) : J n ≤ᵐ[P] A :=
    ae_of_all _ fun ω ↦ ENNReal.rpow_le_rpow (twelfthCut_error_enorm_le g n (ω, z)) (by norm_num)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ J n ω) atTop (𝓝 (0 : ℝ≥0∞)) := by
    refine ae_of_all P fun ω ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_twelfthCutSet g ω z ht] with n hn
    have hh : E n ω = 0 := sub_eq_zero.mpr (indicator_of_mem hn _)
    simp only [J, hh, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 12)]
  have hdc : Tendsto (fun n ↦ ∫⁻ ω, J n ω ∂P) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence (μ := P) (F := J) (f := fun _ ↦ 0) A hm hbound hA hlim
  change Tendsto (fun n ↦ eLpNorm (E n) 12 P) atTop (𝓝 0)
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (12 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  have h : Tendsto (fun n ↦ (∫⁻ ω, J n ω ∂P) ^ (1 / 12 : ℝ))
      atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / 12 : ℝ))) :=
    (ENNReal.continuous_rpow_const.tendsto 0).comp hdc
  simpa only [J, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 12)] using h

private theorem tendsto_walshMixedEnergy12_twelfthCut_sub_zero (g : PredictableL2 F)
    (hfin : walshMixedEnergy12 P g.val ≠ ∞) :
    Tendsto (fun n ↦ walshMixedEnergy12 P ((twelfthCut g n).val - g.val)) atTop (𝓝 0) := by
  have hg := g.predictable.mono F.predictable_le le_rfl
  have hgN (n : ℕ) := (twelfthCut g n).predictable.mono F.predictable_le le_rfl
  let M (z : SpaceTime) := eLpNorm (fun ω ↦ g.val (ω, z)) 12 P
  let D (n : ℕ) (z : SpaceTime) := eLpNorm (fun ω ↦ (twelfthCut g n).val (ω, z) - g.val (ω, z)) 12 P
  have hMm : Measurable M := measurable_walshMixedSection12 (P := P) hg
  have hDm (n : ℕ) : Measurable (D n) := by
    let u : Ω × SpaceTime → ℝ := (twelfthCut g n).val - g.val
    have hu : Measurable u := (hgN n).sub hg
    change Measurable (fun z ↦ eLpNorm (fun ω ↦ u (ω, z)) 12 P)
    exact measurable_walshMixedSection12 (P := P) (g := u) hu
  have hfin' : (∫⁻ z, M z ^ (2 : ℕ) ∂intensity) ≠ ∞ := hfin
  have hM : ∀ᵐ z ∂intensity, M z < ∞ := by
    refine (ae_lt_top (μ := intensity) (hMm.pow_const (2 : ℕ)) hfin').mono fun z hz ↦ ?_
    change M z ^ (2 : ℕ) < ∞ at hz
    refine lt_top_iff_ne_top.mpr fun h ↦ ?_
    rw [h, ENNReal.top_pow (by decide : (2 : ℕ) ≠ 0)] at hz
    exact (lt_irrefl _ hz)
  have hp (n : ℕ) : ∀ᵐ z ∂intensity, D n z ^ 2 ≤ M z ^ 2 := by
    refine ae_of_all intensity fun z ↦ pow_le_pow_left' ?_ 2
    change eLpNorm (fun ω ↦ (twelfthCut g n).val (ω, z) - g.val (ω, z)) 12 P ≤
      eLpNorm (fun ω ↦ g.val (ω, z)) 12 P
    exact eLpNorm_mono_enorm (μ := P) (p := 12)
      (f := fun ω ↦ (twelfthCut g n).val (ω, z) - g.val (ω, z))
      (g := fun ω ↦ g.val (ω, z)) fun ω ↦ twelfthCut_error_enorm_le g n (ω, z)
  have hpow : ∀ᵐ z ∂intensity, Tendsto (fun n ↦ D n z ^ (2 : ℕ)) atTop (𝓝 0) := by
    filter_upwards [hM, ae_noise_positive_time] with z hz ht
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ENNReal.Tendsto.pow (n := 2) (tendsto_twelfthCut_section g z ht hz)
  change Tendsto (fun n ↦ ∫⁻ z, D n z ^ (2 : ℕ) ∂intensity) atTop (𝓝 0)
  simpa only [lintegral_zero] using
    tendsto_lintegral_of_dominated_convergence (μ := intensity) (f := fun _ ↦ 0)
      (fun z ↦ M z ^ (2 : ℕ)) (fun n ↦ (hDm n).pow_const _) hp hfin' hpow

omit [IsProbabilityMeasure P] in
private theorem twelfthCut_bound (g : PredictableL2 F) (n : ℕ) :
    ∀ᵐ z ∂noiseProductMeasure P, |(twelfthCut g n).val z| ≤ (n : ℝ) := by
  refine ae_of_all _ fun z ↦ ?_
  by_cases h : z ∈ twelfthCutSet g n
  · rw [show (twelfthCut g n).val z = g.val z from indicator_of_mem h _]
    exact h.2
  · simp [twelfthCut, indicator_of_notMem h]

omit [IsProbabilityMeasure P] in
private theorem twelfthCut_support (g : PredictableL2 F) (n : ℕ) (ω : Ω) (z : SpaceTime)
    (hz : z ∉ (twelfthWindow n).region) : (twelfthCut g n).val (ω, z) = 0 :=
  indicator_of_notMem (fun h ↦ hz h.1.2) _

/-- The Walsh twelfth-moment inequality for every predictable integrand
with finite squared mixed $L^2(L^{12})$ norm. Whole-space truncations
converge in that norm and satisfy the bounded-window inequality. -/
theorem WhiteNoise.walshIntegral_memLp_twelve_of_mixed (W : WhiteNoise F)
    (g : PredictableL2 F) (hfin : walshMixedEnergy12 P g.val ≠ ∞) :
    MemLp (W.walshIntegral.integral g : Ω → ℝ) 12 P ∧
      eLpNorm (W.walshIntegral.integral g : Ω → ℝ) 12 P ^ 2 ≤ 11 * walshMixedEnergy12 P g.val := by
  apply W.walshIntegral.memLp_twelve_of_mixed_approximation g (twelfthCut g) hfin
    (tendsto_walshMixedEnergy12_twelfthCut_sub_zero g hfin)
  intro n
  have h := W.walshIntegral_memLp_twelve_bounded_window (twelfthCut g n)
    (show (0 : ℝ) ≤ n by positivity) measurableSet_Icc (twelfthWindow n).finite_spatial
    (twelfthCut_support g n) (show (0 : ℝ) ≤ n by positivity) (twelfthCut_bound g n)
  exact h.2

/-- Every predictable integrand of finite mixed energy is approximable in
the mixed norm by chronological simple slabs. Choose one bounded-window
approximation at each truncation level and use the mixed triangle inequality. -/
theorem WhiteNoise.exists_chronological_mixed_approximation (W : WhiteNoise F)
    (g : PredictableL2 F) (hfin : walshMixedEnergy12 P g.val ≠ ∞) :
    ∃ U : ℕ → TwelfthChronologicalApproximation F,
      Tendsto (fun n ↦ walshMixedEnergy12 P ((U n).toPredictableL2.val - g.val)) atTop (𝓝 0) := by
  have hsmall (n : ℕ) : ∃ A : TwelfthChronologicalApproximation F,
      walshMixedEnergy12 P (A.toPredictableL2.val - (twelfthCut g n).val) ≤
        ENNReal.ofReal ((1 / (n + 1 : ℝ)) ^ 2) := by
    obtain ⟨U, hU⟩ := W.exists_chronological_mixed_approximation_bounded_window (twelfthCut g n)
      (show (0 : ℝ) ≤ n by positivity) measurableSet_Icc (twelfthWindow n).finite_spatial
      (twelfthCut_support g n) (show (0 : ℝ) ≤ n by positivity) (twelfthCut_bound g n)
    have hpos : 0 < ENNReal.ofReal ((1 / (n + 1 : ℝ)) ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨k, hk⟩ := (hU.eventually (gt_mem_nhds hpos)).exists
    exact ⟨U k, hk.le⟩
  choose U hU using hsmall
  refine ⟨U, ?_⟩
  let d (n : ℕ) := walshMixedEnergy12 P ((U n).toPredictableL2.val - (twelfthCut g n).val)
  let e (n : ℕ) := walshMixedEnergy12 P ((twelfthCut g n).val - g.val)
  have hδ : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 / (n + 1 : ℝ)) ^ 2)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.pow 2
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ (fun _ ↦ zero_le _) hU
  have he : Tendsto e atTop (𝓝 0) := tendsto_walshMixedEnergy12_twelfthCut_sub_zero g hfin
  have hroot {d : ℕ → ℝ≥0∞} (hd : Tendsto d atTop (𝓝 0)) :
      Tendsto (fun n ↦ d n ^ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ d n ^ (2 : ℝ)⁻¹) atTop (𝓝 ((0 : ℝ≥0∞) ^ (2 : ℝ)⁻¹)) :=
      (ENNReal.continuous_rpow_const.tendsto 0).comp hd
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)] using h
  have hupp : Tendsto (fun n ↦ (d n ^ (2 : ℝ)⁻¹ + e n ^ (2 : ℝ)⁻¹) ^ (2 : ℕ)) atTop (𝓝 0) := by
    simpa only [zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ENNReal.Tendsto.pow (n := 2) ((hroot hd).add (hroot he))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp (fun _ ↦ zero_le _) ?_
  intro n
  have hm₁ := (U n).toPredictableL2.predictable.mono F.predictable_le le_rfl
  have hm₂ := (twelfthCut g n).predictable.mono F.predictable_le le_rfl
  have hm₃ := g.predictable.mono F.predictable_le le_rfl
  have ht := walshMixedEnergy12_add_rpow_le (P := P) (hm₁.sub hm₂) (hm₂.sub hm₃)
  change walshMixedEnergy12 P (((U n).toPredictableL2.val - (twelfthCut g n).val) +
      ((twelfthCut g n).val - g.val)) ^ (2 : ℝ)⁻¹ ≤ _ at ht
  rw [sub_add_sub_cancel] at ht
  have h := pow_le_pow_left' ht 2
  rwa [← ENNReal.rpow_mul_natCast, show (2 : ℝ)⁻¹ * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one] at h

end SBM
