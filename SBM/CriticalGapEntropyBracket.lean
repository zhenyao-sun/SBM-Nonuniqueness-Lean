import SBM.CriticalGapEntropyTail

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Weighted entropy on the event of large mass is bounded by the
clipped log moment at the same time. -/
theorem largeMass_le_clippedLogMoment {K : ℝ} (hK : 0 < K)
    {X : Ω → ℝ} (hX : Integrable X P) (hXm : Measurable X) (hX₀ : 0 ≤ᵐ[P] X) :
    (∫ ω in {ω | Real.exp (K / 2) < X ω}, X ω ∂P) ≤
      (2 / K) * ∫ ω, X ω * min K (Real.log (max 1 (X ω))) ∂P := by
  let D := {ω | Real.exp (K / 2) < X ω}
  let L (ω : Ω) := min K (Real.log (max 1 (X ω)))
  let J (ω : Ω) := X ω * L ω
  have hD : MeasurableSet D := measurableSet_lt measurable_const hXm
  have hL : Measurable L := measurable_const.min ((measurable_const.max hXm).log)
  have hJ : Integrable J P := by
    simpa only [J, mul_comm (X _)] using hX.bdd_mul hL.aestronglyMeasurable
      ⟨K, fun ω => by
        unfold L
        rw [Real.norm_of_nonneg (le_min hK.le (Real.log_nonneg (le_max_left _ _)))]
        exact min_le_left _ _⟩
  rw [← integral_indicator hD, ← integral_const_mul]
  apply integral_mono_ae (hX.indicator hD) (hJ.const_mul _)
  filter_upwards [hX₀] with ω hω
  by_cases hm : ω ∈ D
  · have hExp : 0 < Real.exp (K / 2) := Real.exp_pos _
    have hLog := Real.strictMonoOn_log.monotoneOn (mem_Ioi.mpr hExp)
      (mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left (1 : ℝ) (X ω))))
      (hm.le.trans (le_max_right _ _))
    rw [Real.log_exp] at hLog
    have hBound : K / 2 ≤ L ω := le_min (by linarith) hLog
    rw [indicator_of_mem hm]
    dsimp only [J]
    calc
      X ω = (2 / K) * (X ω * (K / 2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBound hω) (by positivity)
  · rw [indicator_of_notMem hm]
    exact mul_nonneg (by positivity)
      (mul_nonneg hω (le_min hK.le (Real.log_nonneg (le_max_left _ _))))

/-- Remove the positive denominator offset from the bracket test.
The strict positive-gap test makes the limiting ratio well-defined. -/
theorem lintegral_bracket_ratio_le_of_regularized {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {p a : Z → ℝ} (hp : Measurable p) (ha : Measurable a)
    {H : ℝ} {B : ℝ≥0∞}
    (hB : ∀ ν : ℝ, 0 < ν → ν ≤ 1 →
      (∫⁻ z, ENNReal.ofReal (criticalEntropyCurvature ν H (p z) * a z) ∂μ) ≤ B) :
    (∫⁻ z, ENNReal.ofReal (if 0 < p z ∧ p z < H then a z / p z else 0) ∂μ) ≤ B := by
  let ν (n : ℕ) : ℝ := (1 + n)⁻¹
  have hν (n : ℕ) : 0 < ν n := by unfold ν; positivity
  have hν₁ (n : ℕ) : ν n ≤ 1 := by
    unfold ν
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hνlim : Tendsto ν atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    refine tendsto_atTop.2 fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt r
    filter_upwards [eventually_ge_atTop n] with j hj
    exact hn.le.trans ((Nat.cast_le.mpr hj).trans (le_add_of_nonneg_left zero_le_one))
  let R (n : ℕ) (z : Z) := ENNReal.ofReal (if 0 < p z ∧ p z < H then a z / (p z + ν n) else 0)
  have hRm (n : ℕ) : Measurable (R n) :=
    (Measurable.ite ((measurableSet_lt measurable_const hp).inter (measurableSet_lt hp measurable_const))
      (ha.div (hp.add_const _)) measurable_const).ennreal_ofReal
  have hRn (n : ℕ) (z : Z) :
      R n z ≤ ENNReal.ofReal (criticalEntropyCurvature (ν n) H (p z) * a z) := by
    by_cases hz : 0 < p z ∧ p z < H
    · simp [R, hz, criticalEntropyCurvature_eq ⟨hz.1.le, hz.2.le⟩, div_eq_mul_inv, mul_comm]
    · simp [R, hz]
  have hLim (z : Z) : Tendsto (fun n => R n z) atTop
      (𝓝 (ENNReal.ofReal (if 0 < p z ∧ p z < H then a z / p z else 0))) := by
    by_cases hz : 0 < p z ∧ p z < H
    · have hDen : Tendsto (fun n => p z + ν n) atTop (𝓝 (p z)) := by
        simpa only [add_zero] using hνlim.const_add (p z)
      simpa only [R, if_pos hz] using (ENNReal.continuous_ofReal.tendsto (a z / p z)).comp
        (tendsto_const_nhds.div hDen hz.1.ne')
    · simp [R, hz]
  calc
    _ = ∫⁻ z, liminf (fun n => R n z) atTop ∂μ := by
      congr 1
      funext z
      exact (hLim z).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ z, R n z ∂μ) atTop := lintegral_liminf_le hRm
    _ ≤ B := liminf_le_of_frequently_le (Frequently.of_forall fun n =>
      (lintegral_mono (hRn n)).trans (hB (ν n) (hν n) (hν₁ n)))

/-- Entropy bounds the integrated bracket divided by the weighted gap.
Here the exact expected Itô identity is supplied for the actual scalar
pairing, and the terminal clipped moment controls each marginal. -/
theorem lintegral_critical_gap_bracket_le
    (p M b a : ℝ → Ω → ℝ) (hp : Measurable (Function.uncurry p))

    (ha : Measurable (Function.uncurry a))
    {K B C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hOrder : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod P,
      0 ≤ p z.1 z.2 ∧ p z.1 z.2 ≤ M z.1 z.2)
    (hStart : ∀ᵐ ω ∂P, 0 ≤ p 0 ω) (hEnd : ∀ᵐ ω ∂P, 0 ≤ p 1 ω ∧ p 1 ω ≤ M 1 ω)
    (hPt : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (p t) P)
    (hMt : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (M t) P ∧ (∫ ω, M t ω ∂P) = 1)
    (hClip : ∀ t ∈ Icc (0 : ℝ) 1,
      Integrable (fun ω => M t ω * min K (Real.log (max 1 (M t ω)))) P ∧
      (∫ ω, M t ω * min K (Real.log (max 1 (M t ω))) ∂P) ≤ B + 4)
    (hClipEnd : (∫ ω, M 1 ω * min K (Real.log (max 1 (M 1 ω))) ∂P) ≤ B)
    (hbI : Integrable (Function.uncurry b) ((volume.restrict (Ioc (0 : ℝ) 1)).prod P))
    (haI : Integrable (Function.uncurry a) ((volume.restrict (Ioc (0 : ℝ) 1)).prod P))
    (hRates : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod P,
      0 ≤ a z.1 z.2 ∧ |b z.1 z.2| ≤ C * Real.sqrt (p z.1 z.2 * M z.1 z.2))
    (hIto : ∀ ν : ℝ, 0 < ν → ν ≤ 1 →
      (∫ ω, criticalEntropyTest ν (Real.exp K) (p 1 ω) ∂P) =
      (∫ ω, criticalEntropyTest ν (Real.exp K) (p 0 ω) ∂P) +
      ∫ s in Ioc (0 : ℝ) 1, ∫ ω, criticalEntropySlope ν (Real.exp K) (p s ω) * b s ω +
        criticalEntropyCurvature ν (Real.exp K) (p s ω) * a s ω / 2 ∂P) :
    (∫⁻ z, ENNReal.ofReal
        (if 0 < p z.1 z.2 ∧ p z.1 z.2 < Real.exp K then a z.1 z.2 / p z.1 z.2 else 0)
      ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod P) ≤
      ENNReal.ofReal (2 * (4 + B + C * (10 + B))) := by
  let H := Real.exp K
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hH : 1 ≤ H := by simpa [H] using Real.exp_le_exp.mpr hK
  have hLog : Real.log H = K := Real.log_exp _
  have ht₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ht₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hμ : μ univ = 1 := by
    simp [μ, Real.volume_Ioc]
  refine lintegral_bracket_ratio_le_of_regularized hp ha ?_
  intro ν hν hν₁
  let f (z : ℝ × Ω) := criticalEntropySlope ν H (p z.1 z.2) * b z.1 z.2
  let g (z : ℝ × Ω) := criticalEntropyCurvature ν H (p z.1 z.2) * a z.1 z.2
  obtain ⟨R, hR₀, hR⟩ := criticalEntropySlope_bounded (H := H) hν
  have hCont := continuous_iff_continuousAt.mpr (fun r =>
    (hasDerivAt_criticalEntropySlope (H := H) hν r).continuousAt)
  have hf : Integrable f (μ.prod P) :=
    hbI.bdd_mul' (hCont.measurable.comp hp).aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hR (p z.1 z.2)))
  have hg : Integrable g (μ.prod P) :=
    haI.bdd_mul' ((continuous_criticalEntropyCurvature hν).measurable.comp hp).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (criticalEntropyCurvature_bounds hν (p z.1 z.2)).1]
        exact (criticalEntropyCurvature_bounds hν (p z.1 z.2)).2)
  have hg₀ : 0 ≤ᵐ[μ.prod P] g := hRates.mono fun z hz =>
    mul_nonneg (criticalEntropyCurvature_bounds hν (p z.1 z.2)).1 hz.1
  have hF₀ := integrable_criticalEntropyTest (H := H) hν (hPt 0 ht₀)
  have hF₁ := integrable_criticalEntropyTest (H := H) hν (hPt 1 ht₁)
  have hInit : -1 ≤ ∫ ω, criticalEntropyTest ν H (p 0 ω) ∂P := by
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
      integral_mono_ae (integrable_const (-1 : ℝ)) hF₀
        (hStart.mono fun ω hω => criticalEntropyTest_ge_neg_one hν hν₁ hH hω)
  have hFinal : (∫ ω, criticalEntropyTest ν H (p 1 ω) ∂P) ≤ 3 + B := by
    have hBound := integral_mono_ae hF₁ (((hMt 1 ht₁).1.const_mul 3).add (hClip 1 ht₁).1)
      (hEnd.mono fun ω hω => by
        have hm : 0 ≤ M 1 ω := hω.1.trans hω.2
        have hlog : Real.log (max 1 (p 1 ω)) ≤ Real.log (max 1 (M 1 ω)) :=
          Real.strictMonoOn_log.monotoneOn
            (mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left _ _)))
            (mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left _ _))) (max_le_max le_rfl hω.2)
        refine (criticalEntropyTest_le_clipped_log hν hν₁ hH hω.1).trans ?_
        rw [hLog]
        have H := mul_le_mul hω.2 (add_le_add_left (min_le_min_left _ hlog) 3) (by
          exact add_nonneg (by norm_num) (le_min hK (Real.log_nonneg (le_max_left _ _)))) hm
        simpa only [mul_add, mul_comm (M 1 ω) 3] using H)
    change (∫ ω, criticalEntropyTest ν H (p 1 ω) ∂P) ≤
      ∫ ω, 3 * M 1 ω + M 1 ω * min K (Real.log (max 1 (M 1 ω))) ∂P at hBound
    rw [integral_add ((hMt 1 ht₁).1.const_mul 3) (hClip 1 ht₁).1, integral_const_mul,
      (hMt 1 ht₁).2, mul_one] at hBound
    linarith
  have hDrift : (∫ z, |f z| ∂μ.prod P) ≤ C * (10 + B) := by
    rw [integral_prod _ hf.abs]
    have hSlice : ∀ᵐ t ∂μ, ∫ ω, |f (t, ω)| ∂P ≤ C * (10 + B) := by
      have hOrder' := (Measure.ae_ae_of_ae_prod hOrder)
      have hRates' := (Measure.ae_ae_of_ae_prod hRates)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc,
        hOrder', hRates', hf.prod_right_ae] with t ht ho hr hfi
      have ht' := Ioc_subset_Icc_self ht
      let D (ω : Ω) := 3 * C * ((1 + M t ω) / 2) +
        C * (3 * M t ω + M t ω * min K (Real.log (max 1 (M t ω))))
      have hA := hMt t ht'
      have hL := hClip t ht'
      have hLeft : Integrable (fun ω => 3 * C * ((1 + M t ω) / 2)) P :=
        (((integrable_const (1 : ℝ)).add hA.1).div_const _).const_mul _
      have hRight : Integrable
          (fun ω => C * (3 * M t ω + M t ω * min K (Real.log (max 1 (M t ω))))) P :=
        ((hA.1.const_mul _).add hL.1).const_mul _
      have hBound : (∫ ω, |f (t, ω)| ∂P) ≤ ∫ ω, D ω ∂P := by
        apply integral_mono_ae hfi.abs (hLeft.add hRight)
        filter_upwards [ho, hr] with ω hω hRate
        have hm : 0 ≤ M t ω := hω.1.trans hω.2
        have hRoot : Real.sqrt (M t ω) ≤ (1 + M t ω) / 2 := by
          nlinarith [sq_nonneg (Real.sqrt (M t ω) - 1), Real.sq_sqrt hm]
        refine (abs_criticalEntropySlope_mul_drift_le hν hν₁ hH hω.1 hω.2 hC hRate.2).trans ?_
        simp only [Pi.add_apply]
        rw [hLog, mul_add (C * M t ω)]
        linarith only [mul_le_mul_of_nonneg_left hRoot (show 0 ≤ 3 * C by positivity)]
      unfold D at hBound
      rw [integral_add hLeft hRight, integral_const_mul, integral_const_mul,
        integral_div, integral_add (integrable_const (1 : ℝ)) hA.1, integral_const,
        measureReal_univ_eq_one, one_smul, hA.2, integral_add (hA.1.const_mul 3) hL.1,
        integral_const_mul, hA.2, mul_one] at hBound
      nlinarith only [hBound, mul_le_mul_of_nonneg_left hL.2 hC]
    have hConst : Integrable (fun _ : ℝ => C * (10 + B)) μ := by
      haveI : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
      exact integrable_const _
    exact (integral_mono_ae hf.abs.integral_prod_left hConst hSlice).trans_eq (by
      rw [integral_const, measureReal_def, hμ, ENNReal.toReal_one, one_smul])
  have hDrift' : -(C * (10 + B)) ≤ ∫ z, f z ∂μ.prod P := by
    have H := (neg_le_abs (∫ z, f z ∂μ.prod P)).trans (abs_integral_le_integral_abs.trans hDrift)
    linarith
  have hExact := hIto ν hν hν₁
  have hSwap : (∫ s in Ioc (0 : ℝ) 1, ∫ ω, f (s, ω) + g (s, ω) / 2 ∂P) =
      (∫ z, f z ∂μ.prod P) + (∫ z, g z ∂μ.prod P) / 2 := by
    change (∫ s, ∫ ω, f (s, ω) + g (s, ω) / 2 ∂P ∂μ) = _
    have hfg : Integrable (fun z => f z + g z / 2) (μ.prod P) := hf.add (hg.div_const 2)
    rw [← integral_prod _ hfg, integral_add hf (hg.div_const 2), integral_div]
  change (∫ ω, criticalEntropyTest ν H (p 1 ω) ∂P) =
    (∫ ω, criticalEntropyTest ν H (p 0 ω) ∂P) +
      ∫ s in Ioc (0 : ℝ) 1, ∫ ω, f (s, ω) + g (s, ω) / 2 ∂P at hExact
  rw [hSwap] at hExact
  have hG : (∫ z, g z ∂μ.prod P) ≤ 2 * (4 + B + C * (10 + B)) := by linarith
  change (∫⁻ z, ENNReal.ofReal (g z) ∂μ.prod P) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hg hg₀]
  exact ENNReal.ofReal_le_ofReal hG

end SBM
