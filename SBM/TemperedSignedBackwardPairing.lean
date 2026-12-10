import SBM.TemperedBackwardPairing
import SBM.SignedBackwardFreePairing
import SBM.TemperedSignedBackwardCentered

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

/-- The signed backward test on the actual solution
has the exact restart-source pairing drift and the square-root Walsh noise. -/
theorem HasTentPointwiseMildEquations.tentLimit_signed_backward
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {G D : ℝ × ℝ → ℝ} {T M N : ℝ} (h : SignedBackwardHeatTest G D T M N)
    (hM : 0 ≤ M) (hN : 0 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
    ∃ k : PredictableL2 (temperedLimitBasis μ),
      (k.val = fun z => (if 0 < z.2.1 ∧ z.2.1 < t then G z.2 else 0) * tentLimitCoefficient μ j z) ∧
      ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
        (∫ x, G (t, x) * tentLimitField μ j q t x) =
          (∫ x, G (0, x) * tent x) + W.walshIntegral.integral k q +
            ∫ s in 0..t, ∫ x, D (s, x) * tentLimitField μ j q s x := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  obtain ⟨k, hk, hCentered⟩ := hMild.tentLimit_signed_backward_centered j hNonneg h hM hN ht
  have hT := ht.1.trans ht.2
  have hTentI := continuous_tent.integrable_of_hasCompactSupport (μ := volume) tent_hasCompactSupport
  have hFree := h.freeHeat_pairing_restart hM hN continuous_tent.measurable hTentI ht
  have hG (x : ℝ) : |G (t, x)| ≤ M :=
    (h.test_bound t ht x).trans (mul_le_of_le_one_right hM
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))))
  have hGc : Continuous (fun x => G (t, x)) :=
    h.test_continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)
  have hGI : Integrable (fun x => G (t, x)) :=
    (integrable_exp_neg_abs_real.const_mul M).mono' hGc.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using h.test_bound t ht x)
  have hEndpoint := (hMild.integrable_tentLimit_pairings j hNonneg hGc.measurable hGI
    ((measurable_const (a := t)).prodMk measurable_id)).prod_left_ae
  have hEndHeat := integrable_testedFreeHeat hTentI hGc.measurable hG t
  let φ (s x : ℝ) := D (clampTime T s, x)
  let ν := volume.restrict (Ioc 0 t)
  letI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hφC : Continuous (fun p : ℝ × ℝ => φ p.1 p.2) :=
    continuous_timeClampedTest hT h.drift_continuous
  have hφI : Integrable (fun z : ℝ × ℝ => φ z.1 z.2) (ν.prod volume) := by
    apply ((integrable_const (1 : ℝ)).mul_prod (integrable_exp_neg_abs_real.const_mul N)).mono'
      hφC.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs, one_mul] using h.drift_bound
        (clampTime T z.1) (clampTime_mem_Icc hT _) z.2
  have hφEq (s : ℝ) (hs : s ∈ Icc 0 t) : φ s = fun x => D (s, x) := by
    funext x
    simp only [φ, clampTime_eq_self (show s ∈ Icc 0 T from ⟨hs.1, hs.2.trans ht.2⟩)]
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
      (∫ s in 0..t, ∫ x, D (s, x) *
        (tentLimitField μ j q s x - heatFlow tent s x)) =
          (∫ s in 0..t, ∫ x, D (s, x) * tentLimitField μ j q s x) -
          (∫ s in 0..t, ∫ x, D (s, x) * heatFlow tent s x) := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    have he (V : ℝ → ℝ → ℝ) : (∫ s in Ioc (0 : ℝ) t, ∫ x, D (s, x) * V s x) =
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
