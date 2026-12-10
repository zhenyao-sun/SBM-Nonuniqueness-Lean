import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.GeomSum

open MeasureTheory Set

namespace SBM

private theorem halfGeometric_prefix_le (n : ℕ) : (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  have h := geom_sum_mul_neg (1 / 2 : ℝ) n
  have hn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- A dyadically decaying triangular covariance bound gives a second
moment bounded by five times the sum of the diagonal budgets. -/
theorem dyadic_secondMoment_prefix_le
    {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} (X : ℕ → Ω → ℝ) (b : ℕ → ℝ)
    (n : ℕ) (hX : ∀ i < n, MemLp (X i) 2 Q) (hb : ∀ i < n, 0 ≤ b i)
    (hCov : ∀ i < n, ∀ j ≤ i, |∫ ω, X i ω * X j ω ∂Q| ≤ (1 / 2 : ℝ) ^ (i - j) * b i) :
    (∫ ω, (∑ j ∈ Finset.range n, X j ω) ^ 2 ∂Q) ≤ 5 * ∑ j ∈ Finset.range n, b j := by
  let S (k : ℕ) (ω : Ω) := ∑ j ∈ Finset.range k, X j ω
  have hSL (k : ℕ) (hk : k ≤ n) : MemLp (S k) 2 Q := by
    have he : (∑ j ∈ Finset.range k, X j) = S k := by funext ω; simp [S]
    rw [← he]
    exact memLp_finset_sum' _ fun j hj => hX j ((Finset.mem_range.mp hj).trans_le hk)
  have hBound (k : ℕ) (hk : k ≤ n) :
      (∫ ω, S k ω ^ 2 ∂Q) ≤ 5 * ∑ j ∈ Finset.range k, b j := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      have hkn : k < n := lt_of_lt_of_le (Nat.lt_succ_self _) hk
      have hB : 0 ≤ b k := hb k hkn
      have hLi := hSL k hkn.le
      have hki := hX k hkn
      have hP₁ : Integrable (fun ω => S k ω ^ 2) Q := (memLp_two_iff_integrable_sq hLi.aestronglyMeasurable).mp hLi
      have hP₂ : Integrable (fun ω => X k ω ^ 2) Q := (memLp_two_iff_integrable_sq hki.aestronglyMeasurable).mp hki
      have hP₃ : Integrable (fun ω => X k ω * S k ω) Q := hki.integrable_mul hLi
      have hDiag : (∫ ω, X k ω ^ 2 ∂Q) ≤ b k := by
        simpa only [Nat.sub_self, pow_zero, one_mul, ← pow_two] using
          (le_abs_self (∫ ω, X k ω * X k ω ∂Q)).trans (hCov k hkn k le_rfl)
      have hWeights : (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (k - j)) ≤ 2 := by
        have h := Finset.sum_range_reflect (fun j => (1 / 2 : ℝ) ^ j) (k + 1)
        calc
          _ ≤ ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (k - j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ k))
              (fun _ _ _ => by positivity)
          _ ≤ 2 := by simpa only [Nat.add_sub_cancel] using h.trans_le (halfGeometric_prefix_le (k + 1))
      have hCross : (∫ ω, X k ω * S k ω ∂Q) ≤ 2 * b k := by
        simp_rw [S, Finset.mul_sum]
        have he := integral_finset_sum (Finset.range k) (f := fun j ω => X k ω * X j ω)
          (fun j hj => hki.integrable_mul (hX j ((Finset.mem_range.mp hj).trans hkn)))
        rw [he]
        calc
          _ ≤ ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (k - j) * b k :=
            Finset.sum_le_sum fun j hj => (le_abs_self _).trans
              (hCov k hkn j (Finset.mem_range.mp hj).le)
          _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hWeights hB
      have he : (fun ω => S (k + 1) ω ^ 2) =
          fun ω => (S k ω ^ 2 + X k ω ^ 2) + 2 * (X k ω * S k ω) := by
        funext ω
        rw [show S (k + 1) ω = S k ω + X k ω from Finset.sum_range_succ ..]
        ring
      have hInt : (∫ ω, (S k ω ^ 2 + X k ω ^ 2) + 2 * (X k ω * S k ω) ∂Q) =
          (∫ ω, S k ω ^ 2 ∂Q) + (∫ ω, X k ω ^ 2 ∂Q) + 2 * (∫ ω, X k ω * S k ω ∂Q) := by
        have hh := integral_add (hP₁.add hP₂) (hP₃.const_mul 2)
        simp only [Pi.add_apply] at hh
        rw [hh, integral_add hP₁ hP₂, integral_const_mul]
      rw [he, hInt, Finset.sum_range_succ]
      linarith [ih hkn.le]
  exact hBound n le_rfl

end SBM
