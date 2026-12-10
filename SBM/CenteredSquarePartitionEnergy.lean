import SBM.SelectionCenteredBracketMesh

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace SBM

open SBM.SelectionCenteredBracketMesh

/-- Centered square compensators converge in mean square when the
fourth-moment and bracket budgets on each cell are quadratic in its
deterministic budget, with uniformly vanishing largest cell. -/
theorem centered_square_partition_tendsto
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : ℕ → Filtration ℕ mΩ) (l : ℕ → ℕ)
    (X B : ℕ → ℕ → Ω → ℝ) (b : ℕ → ℕ → ℝ)
    {C D : ℝ} (hC : 0 ≤ C)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hb : ∀ n i, i < l n → 0 ≤ b n i ∧ b n i ≤ δ n)
    (hBudget : ∀ n, ∑ i ∈ Finset.range (l n), b n i ≤ D)
    (hXm : ∀ n i, i < l n → StronglyMeasurable[ℱ n (i + 1)] (X n i))
    (hBm : ∀ n i, i < l n → StronglyMeasurable[ℱ n (i + 1)] (B n i))
    (hXi : ∀ n i, i < l n → Integrable (fun ω => X n i ω ^ 4) P)
    (hBi : ∀ n i, i < l n → Integrable (fun ω => B n i ω ^ 2) P)
    (hMom : ∀ n i, i < l n → (∫ ω, X n i ω ^ 4 ∂P) + (∫ ω, B n i ω ^ 2 ∂P) ≤ C * b n i ^ 2)
    (hCenter : ∀ n i, i < l n →
      P[(fun ω => X n i ω ^ 2 - B n i ω) | ℱ n i] =ᵐ[P] 0) :
    let U (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range (l n), (X n i ω ^ 2 - B n i ω)
    (∀ n, MemLp (U n) 2 P) ∧ Tendsto (fun n => ∫ ω, U n ω ^ 2 ∂P) atTop (𝓝 0) := by
  intro U
  let Z (n i : ℕ) (ω : Ω) := X n i ω ^ 2 - B n i ω
  have hZm (n i : ℕ) (hi : i < l n) : StronglyMeasurable[ℱ n (i + 1)] (Z n i) :=
    (((hXm n i hi).measurable.pow_const 2).sub (hBm n i hi).measurable).stronglyMeasurable
  have hMaj (n i : ℕ) (hi : i < l n) :
      Integrable (fun ω => 2 * (X n i ω ^ 4 + B n i ω ^ 2)) P :=
    ((hXi n i hi).add (hBi n i hi)).const_mul 2
  have hPt (n i : ℕ) (ω : Ω) : Z n i ω ^ 2 ≤ 2 * (X n i ω ^ 4 + B n i ω ^ 2) := by
    dsimp only [Z]
    nlinarith [sq_nonneg (X n i ω ^ 2 + B n i ω)]
  have hZi (n i : ℕ) (hi : i < l n) : MemLp (Z n i) 2 P := by
    have hm : AEStronglyMeasurable (Z n i) P :=
      ((hZm n i hi).mono ((ℱ n).le (i + 1))).aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq hm).mpr
    exact (hMaj n i hi).mono' (hm.aemeasurable.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hPt n i ω))
  have hBound (n i : ℕ) (hi : i < l n) : (∫ ω, Z n i ω ^ 2 ∂P) ≤ 2 * C * b n i ^ 2 := by
    have hzi := hZi n i hi
    refine (integral_mono ((memLp_two_iff_integrable_sq hzi.aestronglyMeasurable).mp hzi)
      (hMaj n i hi) (hPt n i)).trans ?_
    rw [integral_const_mul, integral_add (hXi n i hi) (hBi n i hi)]
    linarith [hMom n i hi]
  refine ⟨fun n => memLp_finset_sum _ fun i hi => hZi n i (Finset.mem_range.mp hi), ?_⟩
  have hEn (n : ℕ) : (∫ ω, U n ω ^ 2 ∂P) ≤ 2 * C * D * δ n := by
    change (∫ ω, (∑ i ∈ Finset.range (l n), Z n i ω) ^ 2 ∂P) ≤ _
    rw [integral_sq_sum_centered (ℱ n) (hZm n) (hZi n) (hCenter n)]
    calc
      _ ≤ ∑ i ∈ Finset.range (l n), 2 * C * (δ n * b n i) :=
        Finset.sum_le_sum fun i hi => (hBound n i (Finset.mem_range.mp hi)).trans
          (mul_le_mul_of_nonneg_left (by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (hb n i (Finset.mem_range.mp hi)).2
              (hb n i (Finset.mem_range.mp hi)).1) (by positivity))
      _ = 2 * C * δ n * ∑ i ∈ Finset.range (l n), b n i := by
        simp only [← mul_assoc, Finset.mul_sum]
      _ ≤ 2 * C * δ n * D := mul_le_mul_of_nonneg_left (hBudget n) (mul_nonneg (by positivity) (hδ n))
      _ = _ := by ring
  have ht : Tendsto (fun n => 2 * C * D * δ n) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hδlim.const_mul (2 * C * D)
  exact squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) hEn ht

end SBM
