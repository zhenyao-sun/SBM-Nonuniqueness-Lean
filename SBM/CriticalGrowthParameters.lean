import SBM.CriticalEntropyLogGrowth

namespace SBM

/-- One fixed clipping threshold makes the archived lower reward exceed
four, with a positive mass cutoff and a positive regularization cutoff. -/
theorem exists_critical_growth_threshold {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ K : ℝ, 2 ≤ K ∧ 0 < Real.exp (-(K / 2)) / K ∧ 0 < (K ^ 5)⁻¹ ∧
      4 ≤ (c / 4 * Real.log K - (Real.sqrt 2 / 2 + 168 + 200 * C)) / (42 + 20 * C) - 1 := by
  let B := Real.sqrt 2 / 2 + 168 + 200 * C
  let D := 42 + 20 * C
  let R := max (Real.log 2) ((5 * D + B) / (c / 4))
  let K := Real.exp R
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 2 ≤ K := by
    rw [← Real.exp_log two_pos]
    exact Real.exp_le_exp.mpr (le_max_left _ _)
  refine ⟨K, hK, by positivity, by positivity, ?_⟩
  have hLower : 5 * D + B ≤ c / 4 * Real.log K := by
    rw [show Real.log K = R from Real.log_exp _]
    exact ((div_le_iff₀ (by positivity : 0 < c / 4)).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
  have hFive : 5 ≤ (c / 4 * Real.log K - B) / D :=
    (le_div_iff₀ hD).mpr (by linarith)
  change 4 ≤ (c / 4 * Real.log K - B) / D - 1
  linarith

end SBM
