import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset
open scoped BigOperators

namespace SBM

private theorem sum_Ioc_predecessor_sub (Γ : ℕ → ℝ) {i k : ℕ} (hik : i ≤ k) :
    (∑ j ∈ Ioc i k, (Γ (j - 1) - Γ j)) = Γ i - Γ k := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    rw [sum_Ioc_succ_top hik, ih, Nat.add_one_sub_one]
    ring

/-- On the prefix-count and centered-segment events, the log mass
cannot remain below the restart threshold while losing more than the
prescribed multiple of the dyadic index. -/
theorem dyadic_log_growth_of_segments
    (Γ Λ μ : ℕ → ℝ) (bad : ℕ → ℝ) (N : ℕ)
    {a γ ε ε' C loss : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hC : 0 ≤ C)
    (hGap : 5 * ε + ε' ≤ 4 - loss)
    (hInitial : a ≤ Γ N)
    (hBad₀ : ∀ j, 0 ≤ bad j)
    (hBad : ∀ k ≤ N, (∑ j ∈ range (k + 1), bad j) ≤ ε * (k + 1))
    (hμ₀ : ∀ j ∈ Ioc 0 N, -1 ≤ μ j)
    (hμ : ∀ j ∈ Ioc 0 N, Γ j ≤ γ → 4 - 5 * bad j ≤ μ j)
    (hStep : ∀ j ∈ Ioc 0 N, Λ j - loss ≤ Γ (j - 1) - Γ j)
    (hSeg : ∀ i k : ℕ, i < k → k ≤ N →
      -(ε' * k + C) ≤ ∑ j ∈ Ioc i k, (Λ j - μ j)) :
    ∀ i ≤ N, min a γ - (5 + 5 * ε + C) - (5 * ε + ε') * i ≤ Γ i := by
  classical
  intro i hi
  let b := 5 * ε + ε'
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hOffset : 0 ≤ 5 + 5 * ε + C := by positivity
  have hBaseBound : min a γ - (5 + 5 * ε + C) - b * i ≤ min a γ :=
    sub_le_self _ (mul_nonneg hb (Nat.cast_nonneg _)) |>.trans (sub_le_self _ hOffset)
  by_cases hHigh : γ < Γ i
  · exact (hBaseBound.trans (min_le_right _ _)).trans hHigh.le
  by_cases hiN : i = N
  · subst i
    exact (hBaseBound.trans (min_le_left _ _)).trans hInitial
  have hiN' : i < N := lt_of_le_of_ne hi hiN
  have hEx : ∃ k : ℕ, i < k ∧ k ≤ N ∧ (γ < Γ k ∨ k = N) := ⟨N, hiN', le_rfl, Or.inr rfl⟩
  let k := Nat.find hEx
  obtain ⟨hik, hkN, hk⟩ : i < k ∧ k ≤ N ∧ (γ < Γ k ∨ k = N) := Nat.find_spec hEx
  have hkVal : min a γ ≤ Γ k := by
    rcases hk with h | h
    · exact (min_le_right _ _).trans h.le
    · rw [h]
      exact (min_le_left _ _).trans hInitial
  have hBelow (j : ℕ) (hj : j ∈ Ioc i k) (hjk : j ≠ k) : Γ j ≤ γ := by
    apply le_of_not_gt
    intro hjv
    have hlt := lt_of_le_of_ne (mem_Ioc.mp hj).2 hjk
    exact (not_le_of_gt hlt) (Nat.find_min' hEx
      ⟨(mem_Ioc.mp hj).1, (mem_Ioc.mp hj).2.trans hkN, Or.inl hjv⟩)
  have hMuSum : 4 * ((k : ℝ) - i) - 5 * (ε * (k + 1)) - 5 ≤
      ∑ j ∈ Ioc i k, μ j := by
    have hpoint (j : ℕ) (hj : j ∈ Ioc i k) :
        4 - 5 * bad j - 5 * (if j = k then (1 : ℝ) else 0) ≤ μ j := by
      have hjN : j ∈ Ioc 0 N := mem_Ioc.mpr
        ⟨(Nat.zero_le i).trans_lt (mem_Ioc.mp hj).1, (mem_Ioc.mp hj).2.trans hkN⟩
      by_cases h : j = k
      · rw [if_pos h]
        linarith only [hμ₀ j hjN, hBad₀ j]
      · simpa only [if_neg h, mul_zero, sub_zero] using hμ j hjN (hBelow j hj h)
    have hsum := sum_le_sum hpoint
    simp only [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Ioc,
      Nat.cast_sub hik.le, sum_ite_eq', mem_Ioc.mpr ⟨hik, le_rfl⟩, if_true] at hsum
    have hBadSub : ∑ j ∈ Ioc i k, bad j ≤ ε * (k + 1) := by
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hBad₀ n)).trans (hBad k hkN)
      intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hj).2)
    linarith only [hsum, hBadSub]
  have hStepSum := sum_le_sum fun j (hj : j ∈ Ioc i k) =>
    hStep j (mem_Ioc.mpr ⟨(Nat.zero_le i).trans_lt (mem_Ioc.mp hj).1, (mem_Ioc.mp hj).2.trans hkN⟩)
  rw [sum_Ioc_predecessor_sub Γ hik.le, sum_sub_distrib, sum_const, nsmul_eq_mul,
    Nat.card_Ioc, Nat.cast_sub hik.le] at hStepSum
  have hSegSum := hSeg i k hik hkN
  rw [sum_sub_distrib] at hSegSum
  have hLast : 0 ≤ (4 - loss - b) * ((k : ℝ) - i) :=
    mul_nonneg (sub_nonneg.mpr hGap) (sub_nonneg.mpr (by exact_mod_cast hik.le))
  dsimp only [b] at hLast ⊢
  linarith only [hStepSum, hSegSum, hMuSum, hkVal, hLast]

end SBM
