import SBM.TemperedSignedBackwardPairing
import SBM.WalshCrossRate

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal

namespace SBM

open private ae_noiseProduct_time_ne from SBM.TemperedLimitWeakToMild

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- The signed backward pairing has a single Walsh martingale on the
whole test slab and the drift determined by its restart source. -/
theorem HasTentPointwiseMildEquations.tentLimit_signed_backward_martingale
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {G D : ℝ × ℝ → ℝ} {T M N : ℝ} (h : SignedBackwardHeatTest G D T M N)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
    ∃ k : PredictableL2 (temperedLimitBasis μ),
      (k.val = fun z => (if 0 < z.2.1 ∧ z.2.1 < T then G z.2 else 0) * tentLimitCoefficient μ j z) ∧
      Martingale (W.walshProcess k) (temperedLimitBasis μ).filtration μ.completion ∧
      ∀ t ∈ Icc 0 T,
        (fun q => (∫ x, G (t, x) * tentLimitField μ j q t x)) =ᵐ[μ.completion]
        fun q => (∫ x, G (0, x) * tent x) + W.walshProcess k t q +
          ∫ s in 0..t, ∫ x, D (s, x) * tentLimitField μ j q s x := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  obtain ⟨k, hk, _⟩ := hMild.tentLimit_signed_backward j hNonneg h hM hN ⟨hT, le_rfl⟩
  refine ⟨k, hk, W.walshProcess_martingale k, ?_⟩
  intro t ht
  obtain ⟨kₜ, hkₜ, htPair⟩ := hMild.tentLimit_signed_backward j hNonneg h hM hN ht
  have hSame : W.walshIntegral.integral kₜ = W.walshIntegral.integral (k.restrictTime t) := by
    simpa only [one_smul, zero_smul, add_zero] using
      W.walshIntegral.linear 1 0 (k.restrictTime t) (k.restrictTime t) kₜ (by
        filter_upwards [ae_noiseProduct_time_ne μ.completion t] with z hz
        change kₜ.val z = 1 * (timeCut (TemperedLimitSample μ) t).indicator k.val z +
          0 * (timeCut (TemperedLimitSample μ) t).indicator k.val z
        rw [hkₜ, one_mul, zero_mul, add_zero]
        change (if 0 < z.2.1 ∧ z.2.1 < t then G z.2 else 0) * tentLimitCoefficient μ j z =
          (timeCut (TemperedLimitSample μ) t).indicator k.val z
        by_cases hb : 0 < z.2.1 ∧ z.2.1 < t
        · have hcut : z ∈ timeCut (TemperedLimitSample μ) t := ⟨mem_univ _, ⟨hb.1, hb.2.le⟩, mem_univ _⟩
          have hWide : 0 < z.2.1 ∧ z.2.1 < T := ⟨hb.1, hb.2.trans_le ht.2⟩
          simp only [if_pos hb, indicator_of_mem hcut, hk, if_pos hWide]
        · have hcut : z ∉ timeCut (TemperedLimitSample μ) t := by
            rintro ⟨_, ⟨hpos, hle⟩, _⟩
            exact hb ⟨hpos, lt_of_le_of_ne hle hz⟩
          rw [if_neg hb, indicator_of_notMem hcut, zero_mul])
  have hNoise : (W.walshIntegral.integral kₜ : TemperedLimitSample μ → ℝ) =ᵐ[μ.completion]
      W.walshProcess k t := by
    rw [hSame]
    exact (W.walshProcess_ae_eq k t).symm
  filter_upwards [htPair, hNoise] with q hq hqM
  change W.walshIntegral.integral kₜ q = W.walshProcess k t q at hqM
  rw [hqM] at hq
  exact hq

/-- Two moving tests on the same field have exactly their product
against the field as the instantaneous Walsh cross-bracket rate. -/
theorem tentLimit_crossEnergy_of_backward_tests
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {G H : ℝ × ℝ → ℝ} {T : ℝ} (k l : PredictableL2 (temperedLimitBasis μ))
    (hk : k.val = fun z => (if 0 < z.2.1 ∧ z.2.1 < T then G z.2 else 0) * tentLimitCoefficient μ j z)
    (hl : l.val = fun z => (if 0 < z.2.1 ∧ z.2.1 < T then H z.2 else 0) * tentLimitCoefficient μ j z)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    k.crossEnergy l t =ᵐ[μ.completion] fun q =>
      ∫ s in 0..t, ∫ x, (G (s, x) * H (s, x)) * tentLimitField μ j q s x := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  refine (k.crossEnergy_ae_eq_integral_crossRate l ht.1).trans ?_
  filter_upwards [hNonneg] with q hq
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 t) measurableSet_Ioo] with s hs
  unfold PredictableL2.crossRate
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [hk, hl, if_pos (show 0 < s ∧ s < T from ⟨hs.1, hs.2.trans_le ht.2⟩),
      tentLimitCoefficient, tentLimitField, if_pos hs.1]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hq s hs.1.le x)]

end SBM
