import SBM.FrozenInitialGrowthScreens
import SBM.DyadicScreenCenter
import SBM.FrozenNormalizedCenter

open Filter Set MeasureTheory Finset
open SBM.SelectionInitialScreens SBM.SelectionPacking SBM.SelectionScreenInitialEnvelope

namespace SBM

theorem frozenGrowthScale_eq_dyadicRadius (N j : ℕ) (hj : j ≤ N) :
    frozenGrowthScale N j = dyadicRadius j := by
  rw [frozenGrowthScale, min_eq_left hj, dyadicRadius, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  simp only [one_div, inv_pow]

/-- The lower-field prefix bound at the selected center gives the
backward-heated prefix bounds on any cell center within one mesh
radius, with a uniform adjustment to the Gaussian weight. -/
theorem centered_frozen_heat_screen_prefix (a center X : ℝ) (N : ℕ) {α A : ℝ}
    (hα : 0 ≤ α) (hα' : 2*α*(1+2*(3/16)) ≤ 3/16)
    (hCenter : |X-center| ≤ Real.sqrt (frozenGrowthScale N N))
    {v : ℝ → ℝ} (hvi : Integrable v) (hv₀ : ∀ x, 0 ≤ v x)
    (hA : prefixScreen N (fun j => fieldDyadicScreen α X j v) ≤ A) :
    ∀ n ≤ N+1,
    (∑ j ∈ Finset.range n, (∫ x, heatFlow
      (fun y => Real.exp (-(3/16 : ℝ)*((y-center)/Real.sqrt (frozenGrowthScale N j))^2))
      (frozenGrowthTime a N j-a) x * v x) / frozenGrowthScale N j) ≤
        (Real.exp (2*α)*A)*n := by
  have hPos : prefixScreen N (fun j => fieldDyadicScreen (2*α) center j v) ≤ Real.exp (2*α)*A :=
    fieldDyadicPrefix_move_center_le hα (by rwa [← frozenGrowthScale_eq_dyadicRadius N N le_rfl]) hvi hv₀ hA
  rw [prefixScreen_le_iff] at hPos
  intro n hn
  cases n with
  | zero => simp
  | succ k =>
    have hk : k ≤ N := Nat.le_of_succ_le_succ hn
    refine (sum_le_sum (fun j hj => ?_)).trans (by simpa [Nat.cast_succ] using hPos k hk)
    have hjN : j ≤ N := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hk
    have h := frozenGrowth_initial_heat_screen_le a center N j (by linarith : 0 ≤ 2*α) hα' hvi hv₀
    exact h.trans_eq (by
      unfold fieldDyadicScreen gaussianTest
      rw [← frozenGrowthScale_eq_dyadicRadius N j hjN, div_eq_mul_inv,
        mul_comm _ (frozenGrowthScale N j)⁻¹, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by ring)

end SBM
