import SBM.CriticalGrowthParameters
import SBM.CriticalWeightedEntropyTest
import SBM.IntervalAbsorptionGaussianBarrier

open MeasureTheory Set

namespace SBM

/-- Fixed constants for the screened-prefix, entropy, and interval
estimates. They are independent of the replay and dyadic scale. -/
theorem exists_frozen_growth_parameters
    {κ δ B C : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ ε β A R L K z ξ : ℝ,
      0 < ε ∧ 0 < β ∧ 0 < A ∧ 0 < R ∧ 2 ≤ K ∧ 0 < z ∧ 0 < ξ ∧
      6 * ε ≤ 4 - Real.log 2 ∧ 6 * ε + β ≤ κ * Real.log 2 ∧
      2 * (B + 1 / 2 + (4 * C + 7) + A) ≤ ε * R ∧
      20 * (B + 1 / 2 + (4 * C + 6)) / A ^ 2 ≤ δ / 6 ∧
      Real.exp (-L) / (1 - Real.exp (-β)) ≤ δ / 3 ∧
      z = Real.exp (-(K / 2)) / K ∧ ξ = (K ^ 5)⁻¹ ∧
      ∃ (φ : ℝ → ℝ) (C₀ : ℝ), ContDiff ℝ 2 φ ∧ Integrable φ ∧ 0 ≤ C₀ ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x, |x| ≤ 1 / 2 → φ x = 1) ∧
      (∀ x ∉ Icc (-1 : ℝ) 1, φ x = 0) ∧
      (∀ x, |deriv (deriv φ) x| ≤ C₀ * Real.sqrt (φ x)) ∧
      let c := Real.exp (-(2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) * R) *
        (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2)
      4 ≤ (c / 4 * Real.log K - (Real.sqrt 2 / 2 + 168 + 200 * C₀)) / (42 + 20 * C₀) - 1 := by
  let b := κ * Real.log 2
  have hb : 0 < b := mul_pos hκ (Real.log_pos (by norm_num))
  let ε := min (1 / 10 : ℝ) (b / 12)
  let β := b / 2
  let P := B + 1 / 2 + (4 * C + 6)
  let A := 1 + 120 * P / δ
  let R := max 1 (2 * (B + 1 / 2 + (4 * C + 7) + A) / ε)
  let L := -Real.log ((δ / 3) * (1 - Real.exp (-β)))
  have hε : 0 < ε := lt_min (by norm_num) (by dsimp [b]; positivity)
  have hβ : 0 < β := half_pos hb
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hA₁ : 1 ≤ A := le_add_of_nonneg_right (div_nonneg (by positivity) hδ.le)
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  have hTail : 0 < 1 - Real.exp (-β) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ))
  obtain ⟨φ, C₀, hSmooth, hC₀, hφ, hcore, hsupp, hDiff⟩ := exists_criticalWeightedEntropyTest
  have hφs (x : ℝ) (hx : x ∉ Icc (-1 : ℝ) 1) : φ x = 0 := by
    apply hsupp
    exact le_of_not_gt fun ht => hx (abs_le.mp ht.le)
  have hφI : Integrable φ := hSmooth.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro' isCompact_Icc isClosed_Icc hφs)
  let c := Real.exp (-(2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) * R) *
    (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2)
  obtain ⟨K, hK, hz, hξ, hReward⟩ := exists_critical_growth_threshold (c := c) (by dsimp only [c]; positivity) hC₀
  refine ⟨ε, β, A, R, L, K, _, _, hε, hβ, hA, hR, hK, hz, hξ, ?_, ?_, ?_, ?_, ?_,
    rfl, rfl, φ, C₀, (contDiff_infty.mp hSmooth 2), hφI, hC₀, hφ, hcore, hφs, hDiff, hReward⟩
  · have hlog := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)) (by norm_num)
    linarith [min_le_left (1 / 10 : ℝ) (b / 12)]
  · have hεB := min_le_right (1 / 10 : ℝ) (b / 12)
    change 6 * ε + β ≤ b
    dsimp only [β]
    linarith
  · exact ((div_le_iff₀ hε).mp (le_max_right 1 _)).trans_eq (mul_comm _ _)
  · have he : 120 * P ≤ δ * A := by
      have heq : δ * A = δ + 120 * P := by
        dsimp only [A]
        field_simp [hδ.ne']
      rw [heq]
      linarith
    have hAA : A ≤ A ^ 2 := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hA₁)]
    apply (div_le_iff₀ (sq_pos_of_pos hA)).mpr
    have h := mul_le_mul_of_nonneg_left hAA hδ.le
    dsimp only [P] at he
    nlinarith
  · simp only [L, neg_neg]
    rw [Real.exp_log (mul_pos (show 0 < δ / 3 by positivity) hTail), mul_div_cancel_right₀ _ hTail.ne']

end SBM
