import SBM.SignedBackwardHeatTest

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace SBM

open private PredictableL2.ofDeterministicWeight from SBM.WalshTestedHeat

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- The backward test noise has integrand (G sqrt u), and its
heat-centered drift pairing uses the signed restart source. -/
theorem HasTentPointwiseMildEquations.tentLimit_signed_backward_centered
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
        (∫ x, G (t, x) * (tentLimitField μ j q t x - heatFlow tent t x)) -
          (∫ x, G (0, x) * (tentLimitField μ j q 0 x - tent x)) =
          W.walshIntegral.integral k q +
            ∫ s in 0..t, ∫ x,
              D (s, x) * (tentLimitField μ j q s x - heatFlow tent s x) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  have hT := ht.1.trans ht.2
  have hCt := continuous_timeClampedTest hT h.test_continuous
  have hG (s : ℝ) (hs : s ∈ Icc 0 T) : Continuous (fun x => G (s, x)) :=
    h.test_continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hs, mem_univ x⟩)
  have hGM (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) : |G (s, x)| ≤ M :=
    (h.test_bound s hs x).trans (mul_le_of_le_one_right hM
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))))
  have hGI (s : ℝ) (hs : s ∈ Icc 0 T) : Integrable (fun x => G (s, x)) :=
    (integrable_exp_neg_abs_real.const_mul M).mono' (hG s hs).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using h.test_bound s hs x)
  let K (z : SpaceTime) := if 0 < z.1 ∧ z.1 < t then G z else 0
  have hK : Measurable K := by
    have he : K = fun z => if 0 < z.1 ∧ z.1 < t then G (clampTime T z.1, z.2) else 0 := by
      funext z
      by_cases hz : 0 < z.1 ∧ z.1 < t
      · simp [K, hz, clampTime_eq_self (show z.1 ∈ Icc 0 T from ⟨hz.1.le, hz.2.le.trans ht.2⟩)]
      · simp [K, hz]
    rw [he]
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)) hCt.measurable measurable_const
  have hKi : Integrable (fun p => K p ^ 2) intensity := by
    have hR : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 t) := integrableOn_const (by simp [Real.volume_Ioo])
    have hb : IntegrableOn (fun z : SpaceTime => M ^ 2 * Real.exp (-|z.2|)) (Ioo 0 t ×ˢ (univ : Set ℝ))
        ((volume : Measure ℝ).prod volume) := by
      rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ]
      simpa only [one_mul] using
        (hR.mul_prod (integrable_exp_neg_abs_real.const_mul (M ^ 2)))
    have hI : Integrable ((Ioo 0 t ×ˢ (univ : Set ℝ)).indicator (fun z : SpaceTime => M ^ 2 * Real.exp (-|z.2|)))
        ((volume : Measure ℝ).prod volume) :=
      (integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)).mpr hb
    apply (hI.mono_measure Measure.restrict_le_self).mono' (hK.pow_const 2).aestronglyMeasurable
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_of_nonneg (sq_nonneg (K p))]
    by_cases hp : 0 < p.1 ∧ p.1 < t
    · have hpT : p.1 ∈ Icc 0 T := ⟨hp.1.le, hp.2.le.trans ht.2⟩
      rw [show K p = G p from if_pos hp, indicator_of_mem (show p ∈ Ioo 0 t ×ˢ (univ : Set ℝ) from ⟨hp, mem_univ _⟩)]
      rw [← sq_abs (G p), pow_two, pow_two M, mul_assoc]
      exact mul_le_mul (hGM p.1 hpT p.2) (h.test_bound p.1 hpT p.2) (abs_nonneg _) hM
    · simp [K, hp]
  let c := tentLimitCoefficient μ j
  let k := PredictableL2.ofDeterministicWeight hK (fun p hp => by simp [K, hp.not_gt]) hKi c
    (predictable_tentLimitCoefficient μ j)
    (fun p => (hMild.tentLimitCoefficient_secondMoment j hNonneg p).1)
    (fun p => (hMild.tentLimitCoefficient_secondMoment j hNonneg p).2)
  let φ (s : ℝ≥0) (x : ℝ) := D (clampTime T s, x)
  have hφ : Continuous (fun q : ℝ≥0 × ℝ => φ q.1 q.2) :=
    (continuous_timeClampedTest hT h.drift_continuous).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hφD (s : ℝ≥0) (x : ℝ) : |φ s x| ≤ N * Real.exp (-|x|) :=
    h.drift_bound _ (clampTime_mem_Icc hT s) x
  have hφB (s : ℝ≥0) (x : ℝ) : |φ s x| ≤ N :=
    (hφD s x).trans (mul_le_of_le_one_right hN
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))))
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hEq := hMild.tentLimit_remainder_backward j hNonneg le_rfl ht.1
    (hG 0 h₀) (hG t ht) (hGI 0 h₀) (hGI t ht) (hGM 0 h₀) (hGM t ht)
    φ hφ (integrable_exp_neg_abs_real.const_mul N) hφD hφB k K rfl (h.testedHeatKernel_restart ht)
  refine ⟨k, rfl, ?_⟩
  filter_upwards [hEq] with q hq
  rw [show (∫ s in 0..t, ∫ x, φ s.toNNReal x *
      (tentLimitField μ j q s x - heatFlow tent s x)) =
      ∫ s in 0..t, ∫ x, D (s, x) *
        (tentLimitField μ j q s x - heatFlow tent s x) from by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    simp only [φ, Real.coe_toNNReal _ hs.1, clampTime_eq_self
      (show s ∈ Icc 0 T from ⟨hs.1, hs.2.trans ht.2⟩)]] at hq
  simpa only [heatFlow, lt_irrefl, if_false] using hq

end SBM
