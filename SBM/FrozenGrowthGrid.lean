import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat

open Set

namespace SBM

/-- The physical growth grid read backwards from the unit scale.
After the finite grid, the clock stays at the freeze time. -/
noncomputable def frozenGrowthScale (N i : ℕ) : ℝ := (1 / 2 : ℝ) ^ min i N

noncomputable def frozenGrowthTime (a : ℝ) (N i : ℕ) : ℝ :=
  a + frozenGrowthScale N i - frozenGrowthScale N N

theorem frozenGrowthScale_pos (N i : ℕ) : 0 < frozenGrowthScale N i := by
  unfold frozenGrowthScale
  positivity

theorem frozenGrowthScale_antitone (N : ℕ) : Antitone (frozenGrowthScale N) := by
  intro i j hij
  exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num)).mpr
    (min_le_min_right _ hij)

theorem frozenGrowthScale_div (N : ℕ) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ i) :
    frozenGrowthScale N i / frozenGrowthScale N j = (1 / 2 : ℝ) ^ (i - j) := by
  simp only [frozenGrowthScale, min_eq_left hi, min_eq_left (hj.trans hi)]
  apply (div_eq_iff (by positivity)).2
  rw [← pow_add, Nat.sub_add_cancel hj]

theorem frozenGrowthScale_log (N : ℕ) {i : ℕ} (hi : i ≤ N) :
    Real.log (frozenGrowthScale N i) = -(i : ℝ) * Real.log 2 := by
  simp only [frozenGrowthScale, min_eq_left hi, Real.log_pow, one_div, Real.log_inv]
  ring

theorem frozenGrowthScale_prev (N : ℕ) {i : ℕ} (hi : i ∈ Finset.Ioc 0 N) :
    frozenGrowthScale N (i - 1) = 2 * frozenGrowthScale N i := by
  obtain ⟨hi₀, hiN⟩ := Finset.mem_Ioc.mp hi
  have hprev : i - 1 ≤ N := (Nat.sub_le i 1).trans hiN
  simp only [frozenGrowthScale, min_eq_left hiN, min_eq_left hprev]
  rw [show (1 / 2 : ℝ) ^ i = (1 / 2) ^ (i - 1) * (1 / 2) by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  ring

theorem frozenGrowthTime_antitone (a : ℝ) (N : ℕ) : Antitone (frozenGrowthTime a N) :=
  fun _ _ hij => sub_le_sub_right (add_le_add_left (frozenGrowthScale_antitone N hij) _) _

theorem frozenGrowthTime_endpoints (a : ℝ) (N : ℕ) :
    frozenGrowthTime a N N = a ∧ frozenGrowthTime a N 0 = a + 1 - frozenGrowthScale N N := by
  constructor
  · unfold frozenGrowthTime
    ring
  · simp [frozenGrowthTime, frozenGrowthScale]

theorem frozenGrowthTime_mem (a : ℝ) (N i : ℕ) :
    frozenGrowthTime a N i ∈ Icc a (a + 1 - frozenGrowthScale N N) := by
  have hEq : frozenGrowthTime a N i = frozenGrowthTime a N (min i N) := by
    simp only [frozenGrowthTime, frozenGrowthScale, min_assoc, min_self]
  rw [hEq]
  exact ⟨(frozenGrowthTime_endpoints a N).1.symm.le.trans (frozenGrowthTime_antitone a N (min_le_right i N)),
    (frozenGrowthTime_antitone a N (Nat.zero_le _)).trans (frozenGrowthTime_endpoints a N).2.le⟩

theorem frozenGrowthTime_sub (a : ℝ) (N i j : ℕ) :
    frozenGrowthTime a N j - frozenGrowthTime a N i = frozenGrowthScale N j - frozenGrowthScale N i := by
  unfold frozenGrowthTime
  ring

theorem frozenGrowthTime_prev (a : ℝ) (N : ℕ) {i : ℕ} (hi : i ∈ Finset.Ioc 0 N) :
    frozenGrowthTime a N (i - 1) = frozenGrowthTime a N i + frozenGrowthScale N i := by
  unfold frozenGrowthTime
  rw [frozenGrowthScale_prev N hi]
  ring

end SBM
