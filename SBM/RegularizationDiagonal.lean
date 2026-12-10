import Mathlib.Topology.Instances.Real.Lemmas

open Filter Topology

namespace SBM

/-- Choose one regularization per mesh from the common reference
subsequence. Each fixed-grid event and any prescribed positive
smallness scale hold at the chosen index. -/
theorem exists_strictMono_regularization_diagonal
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (good : ℕ → ℕ → Prop) (hGood : ∀ n, ∀ᶠ k in atTop, good n k) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ n, good n (σ n) ∧ η (σ n) < δ n) ∧
      Tendsto (η ∘ σ) atTop (𝓝 0) := by
  have hf (n : ℕ) : ∀ᶠ k in atTop, good n k ∧ η k < δ n :=
    (hGood n).and (hη.eventually_lt_const (hδ n))
  choose b hb using fun n => eventually_atTop.mp (hf n)
  let σ : ℕ → ℕ := Nat.rec (b 0) fun n a => max (a + 1) (b (n + 1))
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun n => by
    change σ n < max (σ n + 1) (b (n + 1))
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hB (n : ℕ) : b n ≤ σ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  exact ⟨σ, hσ, fun n => hb n _ (hB n), hη.comp hσ.tendsto_atTop⟩

end SBM
