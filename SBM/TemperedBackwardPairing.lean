import SBM.BackwardAbsorptionFreePairing

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

private theorem HasTentPointwiseMildEquations.integrable_abs_tentLimitField_le_one
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    (t x : ℝ) :
    Integrable (fun q => tentLimitField μ j q t x) μ.completion ∧
    (∫ q, |tentLimitField μ j q t x| ∂μ.completion) ≤ 1 := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [tentLimitField, ht.not_gt, ht.not_ge]
  · simpa only [tentLimitField, lt_irrefl, if_false, le_refl, if_true, integrable_const,
      abs_of_nonneg (tent_nonneg x), integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul, true_and] using tent_le_one x
  · obtain ⟨hi, he⟩ := hMild.firstMoment j ht x
    simp only [tentLimitField, if_pos ht]
    refine ⟨hi, ?_⟩
    have hn : (fun q => |(temperedJointField j q).testedValue t x|) =ᵐ[μ.completion]
        fun q => (temperedJointField j q).testedValue t x :=
      hNonneg.mono fun q hq => abs_of_nonneg (hq t ht.le x)
    exact ((integral_congr_ae hn).trans he).trans_le (heatFlow_tent_bounds ht x).2

/-- Pointwise first moments give joint integrability against an arbitrary
integrable family of deterministic space-time tests. -/
theorem HasTentPointwiseMildEquations.integrable_tentLimit_pairings
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {ι : Type*} [MeasurableSpace ι] {ν : Measure ι} [SFinite ν]
    {φ : ι → ℝ} (hφ : Measurable φ) (hφI : Integrable φ ν)
    {site : ι → SpaceTime} (hsite : Measurable site) :
    Integrable (fun p : ι × TemperedLimitSample μ =>
      φ p.1 * tentLimitField μ j p.2 (site p.1).1 (site p.1).2) (ν.prod μ.completion) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let U (p : ι × TemperedLimitSample μ) := tentLimitField μ j p.2 (site p.1).1 (site p.1).2
  have hU := ((predictable_tentLimitField μ j).mono (temperedLimitBasis μ).predictable_le le_rfl).comp
    (measurable_snd.prodMk (hsite.comp measurable_fst))
  have hMeas : Measurable (fun p : ι × TemperedLimitSample μ => φ p.1 * U p) :=
    (hφ.comp measurable_fst).mul hU
  apply (integrable_prod_iff hMeas.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun i => (hMild.integrable_abs_tentLimitField_le_one j hNonneg
    (site i).1 (site i).2).1.const_mul (φ i)), ?_⟩
  refine hφI.abs.mono' hMeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ fun i => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [Real.norm_eq_abs, abs_mul, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left
    (hMild.integrable_abs_tentLimitField_le_one j hNonneg (site i).1 (site i).2).2
    (abs_nonneg _)).trans_eq (mul_one _)

/-- The nonnegative backward absorption test on the actual solution
has the quadratic pairing drift and the square-root Walsh noise. -/
theorem HasTentPointwiseMildEquations.tentLimit_absorption_backward
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {f : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {T M : ℝ} (h : BackwardAbsorptionLogLaplaceTest f G T M)
    {D : ℝ → ℝ} (hD : Integrable D)
    (hGD : ∀ t ∈ Icc 0 T, ∀ x, G (t, x) ≤ D x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
    ∃ k : PredictableL2 (temperedLimitBasis μ),
      (k.val = fun z => (if 0 < z.2.1 ∧ z.2.1 < t then G z.2 else 0) * tentLimitCoefficient μ j z) ∧
      ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
        (∫ x, G (t, x) * tentLimitField μ j q t x) =
          (∫ x, G (0, x) * tent x) + W.walshIntegral.integral k q +
            ∫ s in 0..t, ∫ x, ((1 / 2 : ℝ) * G (s, x) ^ 2) * tentLimitField μ j q s x := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  obtain ⟨k, hk, hCentered⟩ := hMild.tentLimit_absorption_backward_centered j hNonneg h hD hGD ht
  have hT := ht.1.trans ht.2
  have hTentI := continuous_tent.integrable_of_hasCompactSupport (μ := volume) tent_hasCompactSupport
  have hFree := h.freeHeat_pairing_restart continuous_tent.measurable hTentI ht
  have hG (x : ℝ) : |G (t, x)| ≤ M := by
    have he := h.nonneg_bounded (t, x) ⟨ht, mem_univ _⟩
    exact (abs_of_nonneg he.1).trans_le he.2
  have hGI : Integrable (fun x => G (t, x)) :=
    hD.mono' (h.spatial.slices t ht).continuous.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (h.nonneg_bounded (t, x) ⟨ht, mem_univ _⟩).1]
      exact hGD t ht x)
  have hEndpoint := (hMild.integrable_tentLimit_pairings j hNonneg
    (h.spatial.slices t ht).continuous.measurable hGI
    ((measurable_const (a := t)).prodMk measurable_id)).prod_left_ae
  have hEndHeat := integrable_testedFreeHeat hTentI (h.spatial.slices t ht).continuous.measurable hG t
  let φ (s x : ℝ) := backwardQuadraticTest G T s.toNNReal x
  let ν := volume.restrict (Ioc 0 t)
  letI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hCt : Continuous (fun p : ℝ × ℝ => G (clampTime T p.1, p.2)) :=
    h.spatial.value_continuous.comp_continuous (((continuous_clampTime T).comp continuous_fst).prodMk
      continuous_snd) (fun p => ⟨clampTime_mem_Icc hT p.1, mem_univ _⟩)
  have hφC : Continuous (fun p : ℝ × ℝ => φ p.1 p.2) :=
    (continuous_const (y := (1 / 2 : ℝ))).mul
      ((hCt.comp ((continuous_subtype_val.comp (continuous_real_toNNReal.comp continuous_fst)).prodMk
        continuous_snd)).pow 2)
  have hφD (s x : ℝ) : |φ s x| ≤ (M / 2) * D x := by
    let a := clampTime T s.toNNReal
    have ha := clampTime_mem_Icc hT (s.toNNReal : ℝ)
    have hBound := h.nonneg_bounded (a, x) ⟨ha, mem_univ _⟩
    have hM := hBound.1.trans hBound.2
    have he : G (a, x) ^ 2 ≤ M * D x := by
      rw [pow_two]
      exact mul_le_mul hBound.2 (hGD a ha x) hBound.1 hM
    change |(1 / 2 : ℝ) * G (a, x) ^ 2| ≤ _
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hφI : Integrable (fun z : ℝ × ℝ => φ z.1 z.2) (ν.prod volume) := by
    apply ((integrable_const (1 : ℝ)).mul_prod (hD.const_mul (M / 2))).mono' hφC.aestronglyMeasurable
    exact ae_of_all _ fun z => by simpa only [Real.norm_eq_abs, one_mul] using hφD z.1 z.2
  have hφEq (s : ℝ) (hs : s ∈ Icc 0 t) : φ s = fun x => (1 / 2 : ℝ) * G (s, x) ^ 2 := by
    funext x
    simp only [φ, backwardQuadraticTest, Real.coe_toNNReal _ hs.1,
      clampTime_eq_self (show s ∈ Icc 0 T from ⟨hs.1, hs.2.trans ht.2⟩)]
  have hTime := (hMild.integrable_tentLimit_pairings j hNonneg hφC.measurable hφI measurable_id).prod_left_ae
  have hHeat (s : ℝ) (x : ℝ) : |heatFlow tent s x| ≤ 1 :=
    abs_heatFlow_le continuous_tent.measurable (fun x => by rw [abs_of_nonneg (tent_nonneg x)]; exact tent_le_one x) s x
  have hTimeHeat : Integrable (fun z : ℝ × ℝ => φ z.1 z.2 * heatFlow tent z.1 z.2) (ν.prod volume) := by
    refine hφI.abs.mono' (hφC.measurable.mul (measurable_heatFlow_pair continuous_tent.measurable)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hHeat z.1 z.2) (abs_nonneg _)).trans_eq (mul_one _)
  refine ⟨k, hk, ?_⟩
  filter_upwards [hCentered, hEndpoint, hTime] with q hq hEndpointQ hTimeQ
  have hEnd :
      (∫ x, G (t, x) * (tentLimitField μ j q t x - heatFlow tent t x)) =
        (∫ x, G (t, x) * tentLimitField μ j q t x) - (∫ x, G (t, x) * heatFlow tent t x) := by
    simp_rw [mul_sub]
    exact integral_sub hEndpointQ hEndHeat
  have hTimeEq :
      (∫ s in 0..t, ∫ x, ((1 / 2 : ℝ) * G (s, x) ^ 2) *
        (tentLimitField μ j q s x - heatFlow tent s x)) =
          (∫ s in 0..t, ∫ x, ((1 / 2 : ℝ) * G (s, x) ^ 2) * tentLimitField μ j q s x) -
          (∫ s in 0..t, ∫ x, ((1 / 2 : ℝ) * G (s, x) ^ 2) * heatFlow tent s x) := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    have he (V : ℝ → ℝ → ℝ) : (∫ s in Ioc (0 : ℝ) t, ∫ x, ((1 / 2 : ℝ) * G (s, x) ^ 2) * V s x) =
        ∫ s in Ioc (0 : ℝ) t, ∫ x, φ s x * V s x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with s hs
      rw [hφEq s (Ioc_subset_Icc_self hs)]
    simp_rw [he]
    change Integrable (fun z : ℝ × ℝ => φ z.1 z.2 * tentLimitField μ j q z.1 z.2) (ν.prod volume) at hTimeQ
    have hU : Integrable (fun s => ∫ x, φ s x * tentLimitField μ j q s x) ν :=
      hTimeQ.integral_prod_left
    have hV : Integrable (fun s => ∫ x, φ s x * heatFlow tent s x) ν :=
      hTimeHeat.integral_prod_left
    change (∫ s, (∫ x, φ s x * (tentLimitField μ j q s x - heatFlow tent s x)) ∂ν) =
      (∫ s, (∫ x, φ s x * tentLimitField μ j q s x) ∂ν) -
      (∫ s, (∫ x, φ s x * heatFlow tent s x) ∂ν)
    rw [← integral_sub hU hV]
    apply integral_congr_ae
    filter_upwards [hTimeQ.prod_right_ae, hTimeHeat.prod_right_ae] with s hs hsh
    simp_rw [mul_sub]
    exact integral_sub hs hsh
  have hZero : (∫ x, G (0, x) * (tentLimitField μ j q 0 x - tent x)) = 0 := by
    simp [tentLimitField]
  rw [hEnd, hZero, hTimeEq] at hq
  linarith only [hq, hFree]

end SBM
