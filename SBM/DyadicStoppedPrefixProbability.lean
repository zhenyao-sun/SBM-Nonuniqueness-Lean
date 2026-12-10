import SBM.DyadicPrefixProbability

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace SBM

/-- A common survival event can be imposed on all the prefix
bounds. Its failure probability is paid once for the entire grid. -/
theorem dyadic_prefix_bad_probability_of_survival
    {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    (N : ℕ) (X U V : ℕ → Ω → ℝ) {G : Set Ω} (hG : MeasurableSet G)
    (hX : ∀ j < N, Measurable (X j)) (hX₀ : ∀ j < N, 0 ≤ᵐ[Q] X j)
    {B C D A : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 < A)
    (hU : ∀ n ≤ N, AEStronglyMeasurable (U n) Q)
    (hV : ∀ n ≤ N, AEStronglyMeasurable (V n) Q)
    (hUi : ∀ n ≤ N, Integrable (fun ω => U n ω ^ 2) Q)
    (hVi : ∀ n ≤ N, Integrable (fun ω => V n ω ^ 2) Q)
    (hUm : ∀ n ≤ N, (∫ ω, U n ω ^ 2 ∂Q) ≤ C * n)
    (hVm : ∀ n ≤ N, (∫ ω, V n ω ^ 2 ∂Q) ≤ D * n)
    (hBound : ∀ n ≤ N, ∀ᵐ ω ∂Q, ω ∈ G →
      (∑ j ∈ Finset.range n, X j ω) ≤ B * n + (U n ω + V n ω)) :
    Q {ω | ∃ n : ℕ, n ≤ N ∧ 2 * (B + A) * n < ∑ j ∈ Finset.range n, X j ω} ≤
      Q Gᶜ + ENNReal.ofReal (4 * (C + D) / A ^ 2) := by
  let X' (j : ℕ) := G.indicator (X j)
  let Z (n : ℕ) := G.indicator (fun ω => U n ω + V n ω)
  have hDom (n : ℕ) (ω : Ω) : Z n ω ^ 2 ≤ 2 * U n ω ^ 2 + 2 * V n ω ^ 2 := by
    by_cases hω : ω ∈ G
    · simp only [Z, indicator_of_mem hω]
      nlinarith [sq_nonneg (U n ω - V n ω)]
    · simp only [Z, indicator_of_notMem hω, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
  have hMe (n : ℕ) (hn : n ≤ N) : AEStronglyMeasurable (fun ω => Z n ω ^ 2) Q :=
    (((hU n hn).add (hV n hn)).indicator hG).aemeasurable.pow_const _ |>.aestronglyMeasurable
  have hDomI (n : ℕ) (hn : n ≤ N) : Integrable (fun ω => 2 * U n ω ^ 2 + 2 * V n ω ^ 2) Q :=
    (hUi n hn).const_mul 2 |>.add ((hVi n hn).const_mul 2)
  have hZi (n : ℕ) (hn : n ≤ N) : Integrable (fun ω => Z n ω ^ 2) Q :=
    (hDomI n hn).mono' (hMe n hn) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hDom n ω)
  have hZm (n : ℕ) (hn : n ≤ N) : (∫ ω, Z n ω ^ 2 ∂Q) ≤ (2 * (C + D)) * n := by
    refine (integral_mono (hZi n hn) (hDomI n hn) (hDom n)).trans ?_
    rw [integral_add ((hUi n hn).const_mul 2) ((hVi n hn).const_mul 2), integral_const_mul, integral_const_mul]
    linarith [hUm n hn, hVm n hn]
  have hB' (n : ℕ) (hn : n ≤ N) :
      ∀ᵐ ω ∂Q, (∑ j ∈ Finset.range n, X' j ω) ≤ B * n + Z n ω := by
    filter_upwards [hBound n hn] with ω hb
    by_cases hω : ω ∈ G
    · simpa only [X', Z, indicator_of_mem hω] using hb hω
    · simp only [X', Z, indicator_of_notMem hω, Finset.sum_const_zero, add_zero]
      exact mul_nonneg hB (Nat.cast_nonneg _)
  have hP := dyadic_prefix_bad_probability N X' Z (fun j hj => (hX j hj).indicator hG)
    (fun j hj => (hX₀ j hj).mono fun ω h => indicator_nonneg (fun _ _ => h) ω)
    hB (by positivity : 0 ≤ 2 * (C + D)) hA hZi hZm hB'
  have hSub : {ω | ∃ n : ℕ, n ≤ N ∧ 2 * (B + A) * n < ∑ j ∈ Finset.range n, X j ω} ⊆
      Gᶜ ∪ {ω | ∃ n : ℕ, n ≤ N ∧ 2 * (B + A) * n < ∑ j ∈ Finset.range n, X' j ω} := by
    intro ω hω
    by_cases hg : ω ∈ G
    · right
      obtain ⟨j, hj, hbad⟩ := hω
      exact ⟨j, hj, by simpa only [X', indicator_of_mem hg] using hbad⟩
    · exact Or.inl hg
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  refine add_le_add_left (hP.trans_eq ?_) _
  congr 1
  ring

end SBM
