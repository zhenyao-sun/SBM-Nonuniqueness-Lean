import SBM.SelectionInitialScreens

open MeasureTheory Set Finset Filter

namespace SBM.SelectionInitialScreens

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The initial screened field may be random under the selected law.
The pathwise prefix bound controls each expected starting screen
and also controls the pathwise terminal prefix after adding noise. -/
theorem expected_terminal_prefix_le_of_random_start (N : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (B B' R : ℕ → Ω → ℝ)
    (hB : ∀ j ≤ N, Integrable (B j) μ)
    (hB₀ : ∀ᵐ ω ∂μ, ∀ j ≤ N, 0 ≤ B j ω)
    (hStart : ∀ᵐ ω ∂μ, ∀ k ≤ N, (∑ j ∈ range (k + 1), B j ω) ≤ C * ((k : ℝ) + 1))
    (hR : ∀ j ≤ N, MemLp (R j) 2 μ)
    (hVar : ∀ j ≤ N, (∫ ω, R j ω ^ 2 ∂μ) ≤
      (((2 : ℝ)⁻¹) ^ N / ((2 : ℝ)⁻¹) ^ j) * ∫ ω, B j ω ∂μ)
    (hPost : ∀ᵐ ω ∂μ, ∀ j ≤ N, B' j ω ≤ B j ω + |R j ω|)
    (hEnd : Measurable (fun ω => prefixScreen N (fun j => B' j ω)))
    (hEnd₀ : ∀ᵐ ω ∂μ, 0 ≤ prefixScreen N (fun j => B' j ω)) :
    Integrable (fun ω => prefixScreen N (fun j => B' j ω)) μ ∧
      (∫ ω, prefixScreen N (fun j => B' j ω) ∂μ) ≤
        C + Real.sqrt C / (1 - (Real.sqrt 2)⁻¹) := by
  have hSingle (j : ℕ) (hj : j ≤ N) : (∫ ω, B j ω ∂μ) ≤ C * ((j : ℝ) + 1) := by
    calc
      _ ≤ ∫ _ : Ω, C * ((j : ℝ) + 1) ∂μ := by
        apply integral_mono_ae (hB j hj) (integrable_const _)
        filter_upwards [hB₀, hStart] with ω hω hP
        exact (single_le_sum (s := range (j + 1)) (fun i hi =>
          hω i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj))
          (mem_range.mpr (Nat.lt_succ_self j))).trans (hP j hj)
      _ = _ := by simp
  obtain ⟨hErrI, hErr⟩ := expected_prefix_error_le N hC R hR fun j hj =>
    (hVar j hj).trans (mul_le_mul_of_nonneg_left (hSingle j hj) (by positivity))
  have hDom : ∀ᵐ ω ∂μ, prefixScreen N (fun j => B' j ω) ≤
      C + ∑ j ∈ range (N + 1), |R j ω| / ((j : ℝ) + 1) := by
    filter_upwards [hStart, hPost] with ω hω hRω
    exact prefixScreen_le_error N hω hRω
  have hBoundI := (integrable_const C).add hErrI
  have hI : Integrable (fun ω => prefixScreen N (fun j => B' j ω)) μ :=
    hBoundI.mono' hEnd.aestronglyMeasurable (by
      filter_upwards [hDom, hEnd₀] with ω hω h₀
      rw [Real.norm_of_nonneg h₀]
      exact hω)
  refine ⟨hI, (integral_mono_ae hI hBoundI hDom).trans ?_⟩
  change (∫ ω, C + ∑ j ∈ range (N + 1), |R j ω| / ((j : ℝ) + 1) ∂μ) ≤ _
  rw [integral_add (integrable_const C) hErrI]
  simpa only [integral_const, measureReal_univ_eq_one, one_smul] using add_le_add_left hErr C

end SBM.SelectionInitialScreens
