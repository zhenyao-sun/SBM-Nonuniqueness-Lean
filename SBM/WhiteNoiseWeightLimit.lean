import SBM.WhiteNoiseStepWeight
import SBM.WalshConvolutionContinuity
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped BigOperators ENNReal Topology

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
private theorem restricted_law_of_indep {X : Ω → ℝ} (hm : AEMeasurable X P)
    {s : ℝ} {A : Set Ω}
    (hA : MeasurableSet[F.filtration s] A) (hI : Indep ((borel ℝ).comap X) (F.filtration s) P) :
    (P.restrict A).map X = P A • P.map X := by
  ext B hB
  rw [Measure.map_apply_of_aemeasurable (hm.mono_measure Measure.restrict_le_self) hB,
    Measure.restrict_apply' (F.filtration.le s A hA), Measure.smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable hm hB,
    (Indep_iff _ _ _).mp hI _ _ (measurableSet_comap.mpr ⟨B, hB, rfl⟩) hA, mul_comm]

-- The statement for scaled probability laws also applies after restricting
-- to any fixed event in the past.
private theorem gaussian_map_limit {μ : Measure Ω} [IsFiniteMeasure μ] {c : ℝ≥0∞} (hcfinite : c ≠ ∞)
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {v : ℕ → ℝ} {q : ℝ}
    (hm : ∀ n, AEMeasurable (X n) μ) (hYm : AEMeasurable Y μ)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (hv : Tendsto v atTop (𝓝 q)) (hv₀ : ∀ n, 0 ≤ v n) (hq : 0 ≤ q)
    (hLaw : ∀ n, μ.map (X n) = c • gaussianReal 0 (v n).toNNReal) :
    μ.map Y = c • gaussianReal 0 q.toNNReal := by
  letI := (gaussianReal 0 q.toNNReal).smul_finite hcfinite
  apply Measure.ext_of_charFun
  funext r
  let χ := BoundedContinuousFunction.innerProbChar r
  have hchar (Z : Ω → ℝ) (hZ : AEMeasurable Z μ) :
      charFun (μ.map Z) r = ∫ ω, χ (Z ω) ∂μ := by
    rw [charFun_eq_integral_innerProbChar, integral_map hZ χ.continuous.aestronglyMeasurable]
  have hlimit : Tendsto (fun n => charFun (μ.map (X n)) r) atTop
      (𝓝 (charFun (μ.map Y) r)) := by
    simp_rw [hchar _ (hm _), hchar _ hYm]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n =>
      χ.continuous.aestronglyMeasurable.comp_aemeasurable (hm n)) (integrable_const _) ?_ ?_
    · intro n
      exact ae_of_all _ fun ω => by
        rw [BoundedContinuousFunction.innerProbChar_apply, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hae] with ω hω
      exact (χ.continuous.tendsto (Y ω)).comp hω
  have hform (z : ℝ) (hz : 0 ≤ z) :
      charFun (c • gaussianReal 0 z.toNNReal) r =
        c.toReal • Complex.exp (-(z : ℂ) * (r : ℂ) ^ 2 / 2) := by
    rw [charFun_apply_real, integral_smul_measure, ← charFun_apply_real, charFun_gaussianReal]
    simp [Real.coe_toNNReal _ hz, neg_mul, neg_div]
  have hc : Continuous (fun z : ℝ =>
      c.toReal • Complex.exp (-(z : ℂ) * (r : ℂ) ^ 2 / 2)) := by fun_prop
  apply tendsto_nhds_unique hlimit
  rw [hform q hq]
  exact (hc.continuousAt.tendsto.comp hv).congr (fun n => (hform (v n) (hv₀ n)).symm.trans
    (congrArg (fun μ => charFun μ r) (hLaw n).symm))

/-- A common centered Gaussian law and independence of the past pass
to the L² limit of the random variables. -/
theorem gaussian_law_indep_of_tendsto_L2 {s q : ℝ} (hq : 0 ≤ q)
    {X : ℕ → Lp ℝ 2 P} {Y : Lp ℝ 2 P} (hX : Tendsto X atTop (𝓝 Y))
    (hLaw : ∀ n, HasLaw (X n : Ω → ℝ) (gaussianReal 0 q.toNNReal) P)
    (hIndep : ∀ n, Indep ((borel ℝ).comap (X n : Ω → ℝ)) (F.filtration s) P) :
    HasLaw (Y : Ω → ℝ) (gaussianReal 0 q.toNNReal) P ∧
      Indep ((borel ℝ).comap (Y : Ω → ℝ)) (F.filtration s) P := by
  obtain ⟨j, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hX).exists_seq_tendsto_ae
  have hm (n : ℕ) : AEMeasurable (X n : Ω → ℝ) P := (Lp.aestronglyMeasurable _).aemeasurable
  have hYm : AEMeasurable (Y : Ω → ℝ) P := (Lp.aestronglyMeasurable _).aemeasurable
  have hmap : P.map (Y : Ω → ℝ) = gaussianReal 0 q.toNNReal := by
    simpa only [one_smul] using gaussian_map_limit (c := 1) (by simp)
      (fun n => hm (j n)) hYm hae tendsto_const_nhds (fun _ => hq) hq
      (fun n => by simpa only [one_smul] using (hLaw (j n)).map_eq)
  refine ⟨⟨hYm, hmap⟩, ?_⟩
  rw [Indep_iff]
  intro B A hB hA
  obtain ⟨D, hD, rfl⟩ := measurableSet_comap.mp hB
  have hA' := F.filtration.le s A hA
  have hr := Measure.restrict_le_self (μ := P) (s := A)
  have hrestricted : (P.restrict A).map (Y : Ω → ℝ) = P A • gaussianReal 0 q.toNNReal :=
    gaussian_map_limit (measure_ne_top _ _) (fun n => (hm (j n)).mono_measure hr)
      (hYm.mono_measure hr) (hae.filter_mono (ae_mono hr)) tendsto_const_nhds
      (fun _ => hq) hq (fun n => by
        rw [restricted_law_of_indep (hm (j n)) hA (hIndep (j n)), (hLaw (j n)).map_eq])
  have hresult := congrArg (fun μ : Measure ℝ => μ D) (hrestricted.trans
    (congrArg (fun μ : Measure ℝ => P A • μ) hmap.symm))
  simpa only [Measure.map_apply_of_aemeasurable (hYm.mono_measure hr) hD,
    Measure.restrict_apply' hA', Measure.smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable hYm hD, mul_comm (P A)] using hresult

private theorem spatialSimple_law_indep (W : WhiteNoise F) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (w : SimpleFunc ℝ ℝ) (hL : MemLp w 2 volume) :
    let X : Ω → ℝ := W.walshIntegral.integral (PredictableL2.ofSpatialWeight hs hst w.measurable hL)
    HasLaw X (gaussianReal 0 ((t - s) * (∫ y, w y ^ 2)).toNNReal) P ∧
      Indep ((borel ℝ).comap X) (F.filtration s) P := by
  classical
  let J := w.range.erase 0
  let e := Fintype.equivFin J
  let a (i : Fin (Fintype.card J)) : ℝ := (e.symm i : J).val
  let A (i : Fin (Fintype.card J)) : Set ℝ := w ⁻¹' {a i}
  refine W.spatialStepWeight_law_indep hs hst _ A (fun i => w.measurableSet_fiber _) ?_ a w.measurable hL ?_
  · intro i
    apply w.measure_preimage_lt_top_of_memLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp) hL
    exact (Finset.mem_erase.mp (e.symm i).property).1
  · intro y
    let B (z : ℝ) := (w ⁻¹' {z}).indicator (fun _ => z) y
    change w y = ∑ i, B ((e.symm i : J).val)
    rw [e.symm.sum_comp (fun j : J => B j.val)]
    have hj : (∑ j : J, B j.val) = ∑ j ∈ J, B j :=
      (Finset.sum_subtype J (fun _ => Iff.rfl) B).symm
    rw [hj, Finset.sum_eq_single (w y)]
    · simp [B]
    · intro b _ hb
      simp [B, hb.symm]
    · intro hy
      have hz : w y = 0 := by
        by_contra h
        exact hy (Finset.mem_erase.mpr ⟨h, w.mem_range_self y⟩)
      simp [B, hz]

private theorem WhiteNoise.spatialWeight_dist (W : WhiteNoise F)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {u v : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hU : MemLp u 2 volume) (hV : MemLp v 2 volume) :
    dist (W.walshIntegral.integral (PredictableL2.ofSpatialWeight hs hst hu hU))
      (W.walshIntegral.integral (PredictableL2.ofSpatialWeight hs hst hv hV)) =
      Real.sqrt (t - s) * dist (hU.toLp u) (hV.toLp v) := by
  let g : PredictableL2 F := PredictableL2.ofSpatialWeight hs hst hu hU
  let h : PredictableL2 F := PredictableL2.ofSpatialWeight hs hst hv hV
  let k : PredictableL2 F := PredictableL2.ofSpatialWeight hs hst (hu.sub hv) (hU.sub hV)
  have hsub : W.walshIntegral.integral k =
      W.walshIntegral.integral g - W.walshIntegral.integral h := by
    simpa [sub_eq_add_neg] using W.walshIntegral.linear 1 (-1) g h k
      (ae_of_all _ fun z => by
        change spatialWeightIntegrand (u - v) s t z.2 =
          1 * spatialWeightIntegrand u s t z.2 + (-1) * spatialWeightIntegrand v s t z.2
        by_cases hz : z.2.1 ∈ Ioc s t <;> simp [spatialWeightIntegrand, hz, sub_eq_add_neg])
  have hdist : dist (W.walshIntegral.integral g) (W.walshIntegral.integral h) ^ 2 =
      (t - s) * dist (hU.toLp u) (hV.toLp v) ^ 2 := by
    rw [dist_sq_L2_eq_integral, dist_sq_L2_eq_integral]
    have hdistI : (∫ ω, (W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ^ 2 ∂P) =
        ∫ ω, W.walshIntegral.integral k ω ^ 2 ∂P := by
      apply integral_congr_ae
      rw [hsub]
      filter_upwards [Lp.coeFn_sub (W.walshIntegral.integral g) (W.walshIntegral.integral h)] with ω hω
      rw [hω, Pi.sub_apply]
    rw [hdistI]
    change (∫ ω, W.walshIntegral.integral
      (PredictableL2.ofSpatialWeight hs hst (hu.sub hv) (hU.sub hV)) ω ^ 2 ∂P) = _
    rw [W.integral_sq_spatialWeight]
    congr 1
    apply integral_congr_ae
    filter_upwards [hU.coeFn_toLp, hV.coeFn_toLp] with y hy hz
    rw [hy, hz]
  simpa only [Real.sqrt_mul (sub_nonneg.mpr hst), Real.sqrt_sq dist_nonneg] using
    congrArg Real.sqrt hdist

/-- For every measurable spatial L² weight, the Walsh increment is centered
Gaussian with the expected variance and is independent of the past. -/
theorem WhiteNoise.spatialWeight_law_indep (W : WhiteNoise F) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {w : ℝ → ℝ} (hw : Measurable w) (hL : MemLp w 2 volume) :
    let Y : Ω → ℝ := W.walshIntegral.integral (PredictableL2.ofSpatialWeight hs hst hw hL)
    HasLaw Y (gaussianReal 0 ((t - s) * (∫ y, w y ^ 2)).toNNReal) P ∧
      Indep ((borel ℝ).comap Y) (F.filtration s) P := by
  classical
  let u n := SimpleFunc.approxOn w hw (range w ∪ {0}) 0 (by simp) n
  let hU n := SimpleFunc.memLp_approxOn_range hw hL n
  let X n := W.walshIntegral.integral (PredictableL2.ofSpatialWeight hs hst (u n).measurable (hU n))
  let Y := W.walshIntegral.integral (PredictableL2.ofSpatialWeight hs hst hw hL)
  let v n := (t - s) * ∫ y, u n y ^ 2
  let q := (t - s) * ∫ y, w y ^ 2
  have hLp : Tendsto (fun n => (hU n).toLp (u n)) atTop (𝓝 (hL.toLp w)) :=
    SimpleFunc.tendsto_approxOn_range_Lp (by norm_num) hw hL
  have hX : Tendsto X atTop (𝓝 Y) := by
    rw [tendsto_iff_dist_tendsto_zero] at hLp ⊢
    simp only [X, Y, W.spatialWeight_dist hs hst]
    simpa only [mul_zero] using tendsto_const_nhds.mul hLp (a := Real.sqrt (t - s))
  have hv : Tendsto v atTop (𝓝 q) := by
    have hnorm {z : ℝ → ℝ} (hz : MemLp z 2 volume) : ‖hz.toLp z‖ ^ 2 = ∫ y, z y ^ 2 := by
      rw [← dist_zero_right, dist_sq_L2_eq_integral]
      apply integral_congr_ae
      filter_upwards [hz.coeFn_toLp, Lp.coeFn_zero ℝ 2 volume] with y hy h0
      simp only [hy, h0, Pi.zero_apply, sub_zero]
    simpa only [v, q, Function.comp_apply, hnorm] using (((continuous_norm.tendsto (hL.toLp w)).comp hLp).pow 2).const_mul (t - s)
  have hv₀ (n : ℕ) : 0 ≤ v n :=
    mul_nonneg (sub_nonneg.mpr hst) (integral_nonneg fun _ => sq_nonneg _)
  have hq : 0 ≤ q := mul_nonneg (sub_nonneg.mpr hst) (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨j, hj, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hX).exists_seq_tendsto_ae
  have hm (n : ℕ) : AEMeasurable (X n : Ω → ℝ) P := (Lp.aestronglyMeasurable _).aemeasurable
  have hYm : AEMeasurable (Y : Ω → ℝ) P := (Lp.aestronglyMeasurable _).aemeasurable
  have hstep (n : ℕ) := spatialSimple_law_indep W hs hst (u n) (hU n)
  have hmap : P.map (Y : Ω → ℝ) = gaussianReal 0 q.toNNReal := by
    simpa only [one_smul] using gaussian_map_limit (c := 1) (by simp)
      (fun n => hm (j n)) hYm hae (hv.comp hj.tendsto_atTop) (fun n => hv₀ (j n)) hq
      (fun n => by simpa only [one_smul] using (hstep (j n)).1.map_eq)
  refine ⟨⟨hYm, hmap⟩, ?_⟩
  rw [Indep_iff]
  intro B A hB hA
  obtain ⟨D, hD, rfl⟩ := measurableSet_comap.mp hB
  have hA' := F.filtration.le s A hA
  have hr := Measure.restrict_le_self (μ := P) (s := A)
  have hrestricted : (P.restrict A).map (Y : Ω → ℝ) = P A • gaussianReal 0 q.toNNReal :=
    gaussian_map_limit (measure_ne_top _ _) (fun n => (hm (j n)).mono_measure hr)
      (hYm.mono_measure hr) (hae.filter_mono (ae_mono hr)) (hv.comp hj.tendsto_atTop)
      (fun n => hv₀ (j n)) hq (fun n => by
        rw [restricted_law_of_indep (hm (j n)) hA (hstep (j n)).2,
          (hstep (j n)).1.map_eq]
        rfl)
  have hresult := congrArg (fun μ : Measure ℝ => μ D) (hrestricted.trans
    (congrArg (fun μ : Measure ℝ => P A • μ) hmap.symm))
  simpa only [Measure.map_apply_of_aemeasurable (hYm.mono_measure hr) hD,
    Measure.restrict_apply' hA', Measure.smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable hYm hD, mul_comm (P A)] using hresult

end SBM
