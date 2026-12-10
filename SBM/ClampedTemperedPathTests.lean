import SBM.BackwardAbsorptionEnvelope
import SBM.TemperedLimitPathMoments
import SBM.TemperedLimitTestedDrift

open MeasureTheory Set Filter Topology ProbabilityTheory

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue
set_option maxHeartbeats 2000000

theorem monotone_clampTime (T : ℝ) : Monotone (clampTime T) :=
  fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl

/-- The joint limit filtration restricted to a closed test interval
and continued constantly outside the interval. -/
noncomputable def clampedTemperedLimitFiltration (μ : Measure TemperedJointLawSpace) (T : ℝ) :
    Filtration ℝ (inferInstanceAs (MeasurableSpace (TemperedLimitSample μ))) where
  seq t := (temperedLimitBasis μ).filtration (clampTime T t)
  mono' _ _ h := (temperedLimitBasis μ).filtration.mono (monotone_clampTime T h)
  le' t := (temperedLimitBasis μ).filtration.le (clampTime T t)

/-- Spatial pairing against the nonnegative part of one canonical
field, with time clamped to the closed test interval. -/
noncomputable def clampedPositivePairing (μ : Measure TemperedJointLawSpace)
    (j : Fin 2) (T : ℝ) (Ψ : ℝ × ℝ → ℝ) (t : ℝ) (q : TemperedLimitSample μ) : ℝ :=
  ∫ x, Ψ (clampTime T t, x) * max 0 ((temperedJointField j q).testedValue (clampTime T t) x)

private theorem integrable_exp_neg_half_abs :
    Integrable (fun x : ℝ => Real.exp (-(|x| / 2))) := by
  have hi := integrable_exp_neg_abs_real.comp_mul_left' (R := (1 / 2 : ℝ)) (by norm_num)
  convert hi using 1
  funext x
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring_nf

/-- The growing tempered field and the decaying spatial test are
absolutely integrable at every sample and every time. -/
theorem regular_clampedPositivePairing
    (μ : Measure TemperedJointLawSpace) (j : Fin 2) {T : ℝ} (hT : 0 ≤ T)
    {Ψ : ℝ × ℝ → ℝ} (hΨ : ContinuousOn Ψ (Icc 0 T ×ˢ (univ : Set ℝ)))
    {C : ℝ} (hC : 0 ≤ C)
    (hDecay : ∀ t ∈ Icc 0 T, ∀ x, |Ψ (t, x)| ≤ C * Real.exp (-|x|))
    (q : TemperedLimitSample μ) :
    (∀ t, Integrable (fun x => Ψ (clampTime T t, x) *
      max 0 ((temperedJointField j q).testedValue (clampTime T t) x))) ∧
    Continuous (fun t => clampedPositivePairing μ j T Ψ t q) := by
  let v := temperedJointField j q
  obtain ⟨M, hM, hb⟩ := v.uniformGrowth_toSurface.bound T
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hB (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
      |v.testedValue t x| ≤ M * Real.exp (|x| / 2) := by
    have hh := hb v.toSurface (mem_singleton _) (⟨t, ht.1⟩, x) ht.2
    have he : v.testedValue t x = v.toSurface (⟨t, ht.1⟩, x) := by
      simpa only [TemperedPathSpace.testedValue] using v.toSurface.asPath_of_nonneg ht.1 x
    change Real.exp (-(1 / 2 : ℝ) * |x|) * |v.toSurface (⟨t, ht.1⟩, x)| ≤ M at hh
    rw [← he] at hh
    have h := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg ((1 / 2 : ℝ) * |x|))
    rw [mul_right_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul,
      show (1 / 2 : ℝ) * |x| = |x| / 2 by ring] at h
    exact h
  let r := clampTime T
  have hr (t : ℝ) : r t ∈ Icc 0 T := clampTime_mem_Icc hT t
  have hrc : Continuous r := continuous_clampTime T
  have hΨC : Continuous (fun p : ℝ × ℝ => Ψ (r p.1, p.2)) :=
    hΨ.comp_continuous ((hrc.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨hr p.1, mem_univ _⟩)
  have hVC : Continuous (fun p : ℝ × ℝ => max 0 (v.testedValue (r p.1) p.2)) :=
    continuous_const.max (TemperedPathSpace.continuous_testedValue.comp
      (continuous_const.prodMk ((hrc.comp continuous_fst).prodMk continuous_snd)))
  have hJoint := hΨC.mul hVC
  have hMeas (t : ℝ) :
      AEStronglyMeasurable (fun x => Ψ (r t, x) * max 0 (v.testedValue (r t) x)) volume :=
    (hJoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hDom (t x : ℝ) :
      ‖Ψ (r t, x) * max 0 (v.testedValue (r t) x)‖ ≤ (C * M) * Real.exp (-(|x| / 2)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ max 0 (v.testedValue (r t) x) from le_max_left _ _)]
    have hpos : max 0 (v.testedValue (r t) x) ≤ |v.testedValue (r t) x| :=
      max_le (abs_nonneg _) (le_abs_self _)
    refine (mul_le_mul (hDecay _ (hr t) x) (hpos.trans (hB _ (hr t) x)) (le_max_left _ _)
      (mul_nonneg hC (Real.exp_nonneg _))).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    congr 2; ring
  have hi : Integrable (fun x => (C * M) * Real.exp (-(|x| / 2))) := integrable_exp_neg_half_abs.const_mul _
  refine ⟨fun t => hi.mono' (hMeas t) (ae_of_all _ (hDom t)), ?_⟩
  unfold clampedPositivePairing
  exact continuous_of_dominated hMeas (fun t => ae_of_all _ (hDom t)) hi
    (ae_of_all _ fun x => hJoint.comp (continuous_id.prodMk continuous_const))

/-- The clamped spatial pairings are adapted to the clamped joint past. -/
theorem measurable_clampedPositivePairing
    (μ : Measure TemperedJointLawSpace) (j : Fin 2) {T : ℝ} (hT : 0 ≤ T)
    {Ψ : ℝ × ℝ → ℝ} (hΨ : ContinuousOn Ψ (Icc 0 T ×ˢ (univ : Set ℝ))) (t : ℝ) :
    Measurable[clampedTemperedLimitFiltration μ T t] (clampedPositivePairing μ j T Ψ t) := by
  let a := clampTime T t
  have ha := clampTime_mem_Icc hT t
  let Ω := TemperedLimitSample μ
  let m : MeasurableSpace Ω := clampedTemperedLimitFiltration μ T t
  let H (x : ℝ) (q : Ω) := max 0 ((temperedJointField j q).testedValue a x)
  have hH (x : ℝ) : Measurable[m] (H x) :=
    measurable_const.max (measurable_temperedLimit_observations μ a (.inl (j, ⟨a, ha.1, le_rfl⟩, x)))
  have hCont (q : Ω) : Continuous (fun x => H x q) :=
    continuous_const.max (TemperedPathSpace.continuous_testedValue.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hΨa : Continuous (fun x => Ψ (a, x)) :=
    hΨ.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ha, mem_univ _⟩)
  letI : MeasurableSpace Ω := m
  have hm : Measurable (fun z : Ω × ℝ => Ψ (a, z.2) * H z.2 z.1) :=
    (hΨa.measurable.comp measurable_snd).mul
      ((measurable_uncurry_of_continuous_of_measurable hCont hH).comp measurable_swap)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Integrating the clamped spatial pairing up to the current
clamped time remains measurable in that time's joint filtration. -/
theorem measurable_integral_clampedPositivePairing
    (μ : Measure TemperedJointLawSpace) (j : Fin 2) {T : ℝ} (hT : 0 ≤ T)
    {Ψ : ℝ × ℝ → ℝ} (hΨ : ContinuousOn Ψ (Icc 0 T ×ˢ (univ : Set ℝ))) (t : ℝ) :
    Measurable[clampedTemperedLimitFiltration μ T t]
      (fun q => ∫ s in 0..clampTime T t, clampedPositivePairing μ j T Ψ s q) := by
  let a := clampTime T t
  have ha := clampTime_mem_Icc hT t
  let Ω := TemperedLimitSample μ
  let m₀ : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (TemperedLimitSample μ))
  let F : @StochasticBasis Ω m₀ μ.completion := temperedLimitBasis μ
  let m : MeasurableSpace Ω := F.filtration a
  let U (q : Ω) (r x : ℝ) := if 0 < r then (temperedJointField j q).testedValue r x else 0
  have hHist := @StochasticBasis.measurable_history Ω m₀ μ.completion F a ha.1 U
    (predictable_temperedJointField μ j)
  have hΨC : Continuous (fun p : ℝ × ℝ => Ψ (clampTime T p.1, p.2)) :=
    hΨ.comp_continuous (((continuous_clampTime T).comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨clampTime_mem_Icc hT p.1, mem_univ _⟩)
  letI : MeasurableSpace Ω := m
  let V (z : (Ω × ℝ) × ℝ) :=
    Ψ (clampTime T z.1.2, z.2) * max 0 (if z.1.2 ≤ a then U z.1.1 z.1.2 z.2 else 0)
  have hArg : Measurable (fun z : (Ω × ℝ) × ℝ => (z.1.1, (z.1.2, z.2))) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hV : Measurable V := (hΨC.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).mul
    (measurable_const.max (hHist.comp hArg))
  have hInt := ((hV.stronglyMeasurable.integral_prod_right' (ν := volume)).integral_prod_right'
    (ν := volume.restrict (Ioc 0 a))).measurable
  convert hInt using 1
  funext q
  change (∫ s in 0..a, clampedPositivePairing μ j T Ψ s q) = ∫ s in Ioc 0 a, ∫ x, V ((q, s), x)
  rw [intervalIntegral.integral_of_le ha.1]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have hsA : s ≤ a := hs.2
  simp only [clampedPositivePairing, V, U, if_pos hs.1, if_pos hsA,
    clampTime_eq_self (show s ∈ Icc 0 T from ⟨hs.1.le, hs.2.trans ha.2⟩)]

end SBM
