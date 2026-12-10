import SBM.WalshTwelfthSimpleSlabs

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- On functions supported in one space-time window, the product
$L^{12}$ metric controls the mixed $L^2(L^{12})$ metric. The exact volume
factor in the squared estimate is the window measure to the power $5/6$. -/
theorem walshMixedEnergy12_le_product_on_window {g : Ω × SpaceTime → ℝ}
    (hg : Measurable g) {A : Set SpaceTime} (hA : MeasurableSet A)
    (hsupp : ∀ ω z, z ∉ A → g (ω, z) = 0) :
    walshMixedEnergy12 P g ≤ eLpNorm g 12 (noiseProductMeasure P) ^ 2 *
      intensity A ^ (5 / 6 : ℝ) := by
  let M (z : SpaceTime) := eLpNorm (fun ω ↦ g (ω, z)) 12 P
  let B : SpaceTime → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  have hM : Measurable M := measurable_walshMixedSection12 hg
  have hB : Measurable B := measurable_const.indicator hA
  have houtside (z : SpaceTime) (hz : z ∉ A) : M z = 0 := by
    have he : (fun ω ↦ g (ω, z)) = 0 := funext fun ω ↦ hsupp ω z hz
    simp [M, he]
  have hEnergy : walshMixedEnergy12 P g = ∫⁻ z, M z ^ 2 * B z ∂intensity := by
    apply lintegral_congr
    intro z
    change M z ^ 2 = _
    by_cases hz : z ∈ A
    · simp [B, hz, indicator_of_mem]
    · simp [B, hz, houtside z hz]
  have hconj : (6 : ℝ).HolderConjugate (6 / 5) := by
    norm_num [Real.holderConjugate_iff]
  have hMpow (z : SpaceTime) :
      (M z ^ (2 : ℕ)) ^ (6 : ℝ) =
        ∫⁻ ω, ‖g (ω, z)‖ₑ ^ (12 : ℝ) ∂P := by
    rw [← ENNReal.rpow_natCast_mul]
    change (eLpNorm (fun ω ↦ g (ω, z)) 12 P) ^ ((2 : ℝ) * 6) = _
    rw [show (2 : ℝ) * 6 = 12 by norm_num,
      eLpNorm_eq_eLpNorm' (by norm_num : (12 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    exact (lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 12)).symm
  have hBpow (z : SpaceTime) : B z ^ (6 / 5 : ℝ) = B z := by
    by_cases hz : z ∈ A
    · simp [B, hz, indicator_of_mem]
    · simp [B, hz, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
  rw [hEnergy]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq intensity hconj
    (hM.pow_const (2 : ℕ)).aemeasurable hB.aemeasurable).trans_eq ?_
  simp_rw [hMpow, hBpow, B, lintegral_indicator_const hA, one_mul,
    ← lintegral_prod_symm' _ (hg.enorm.pow_const (12 : ℝ)), noiseProductMeasure]
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (12 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top, ← ENNReal.rpow_mul_natCast]
  norm_num

variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- On a finite window it suffices to construct the chronological simple
approximation in the product $L^{12}$ metric. -/
theorem WalshIntegral.memLp_twelve_of_chronological_product_approximation
    (I : WalshIntegral W) (g : PredictableL2 F) (A : ℕ → TwelfthChronologicalApproximation F)
    {K : Set SpaceTime} (hK : MeasurableSet K) (hKfin : intensity K ≠ ∞)
    (hfin : walshMixedEnergy12 P g.val ≠ ∞)
    (hsupp : ∀ n ω z, z ∉ K → (A n).toPredictableL2.val (ω, z) = g.val (ω, z))
    (hconv : Tendsto (fun n ↦ eLpNorm ((A n).toPredictableL2.val - g.val) 12 (noiseProductMeasure P))
      atTop (𝓝 0)) :
    MemLp (I.integral g : Ω → ℝ) 12 P ∧
      eLpNorm (I.integral g : Ω → ℝ) 12 P ^ 2 ≤ 11 * walshMixedEnergy12 P g.val := by
  apply I.memLp_twelve_of_chronological_approximation g A hfin
  have hpow := ENNReal.Tendsto.pow (n := 2) hconv
  have hprod := ENNReal.Tendsto.mul_const (b := intensity K ^ (5 / 6 : ℝ)) hpow
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKfin))
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] at hprod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod (fun _ ↦ zero_le _) ?_
  intro n
  exact walshMixedEnergy12_le_product_on_window
    (((A n).toPredictableL2.predictable.mono F.predictable_le le_rfl).sub
      (g.predictable.mono F.predictable_le le_rfl))
    hK (fun ω z hz ↦ sub_eq_zero.mpr (hsupp n ω z hz))

end SBM
