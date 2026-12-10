import SBM.SelectionWalshGapComparison
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace SBM.SelectionLatticeScalarGrid

open MeasureTheory Filter Finset Set
open scoped Topology

/-- The equispaced mesh with `n+1` cells on the fixed time horizon. -/
noncomputable def grid (T : ℝ) (n i : ℕ) : ℝ := T * (i : ℝ) / ((n : ℝ) + 1)

theorem grid_zero (T : ℝ) (n : ℕ) : grid T n 0 = 0 := by simp [grid]

theorem grid_end (T : ℝ) (n : ℕ) : grid T n (n + 1) = T := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem grid_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Monotone (grid T n) :=
  fun _ _ hij => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) hT) (by positivity)

theorem grid_mem {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {i : ℕ} (hi : i ≤ n + 1) :
    grid T n i ∈ Icc 0 T := by
  refine ⟨?_, ?_⟩
  · simpa only [grid_zero] using grid_mono hT n (Nat.zero_le i)
  · simpa only [grid_end] using grid_mono hT n hi

theorem grid_step (T : ℝ) (n i : ℕ) : grid T n (i + 1) - grid T n i = T / ((n : ℝ) + 1) := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

theorem grid_width_tendsto (T : ℝ) :
    Tendsto (fun n : ℕ => T / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [mul_zero, div_eq_mul_inv, one_mul] using
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T)

/-- Weighted left-point quadrature of a time density, with continuity
required only of the weight. -/
theorem grid_quadrature {T : ℝ} (hT : 0 ≤ T) {q w : ℝ → ℝ}
    (hq : IntegrableOn q (Ioc 0 T))
    (hwq : IntegrableOn (fun s => w s * q s) (Ioc 0 T))
    (hw : ContinuousOn w (Icc 0 T)) :
    Tendsto (fun n => ∑ i ∈ range (n + 1), w (grid T n i) *
      ∫ s in Ioc (grid T n i) (grid T n (i + 1)), q s) atTop
      (𝓝 (∫ s in Ioc 0 T, w s * q s)) := by
  let Q (n : ℕ) := ∑ i ∈ range (n + 1), w (grid T n i) *
    ∫ s in Ioc (grid T n i) (grid T n (i + 1)), q s
  let J := ∫ s in Ioc 0 T, w s * q s
  let V := ∫ s in Ioc 0 T, |q s|
  have hV : 0 ≤ V := integral_nonneg fun _ => abs_nonneg _
  have hsub (n i : ℕ) (hi : i < n + 1) : Ioc (grid T n i) (grid T n (i + 1)) ⊆ Ioc 0 T :=
    Ioc_subset_Ioc (grid_mem hT n hi.le).1 (grid_mem hT n hi).2
  have hsum {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 T)) (n : ℕ) :
      (∑ i ∈ range (n + 1), ∫ s in Ioc (grid T n i) (grid T n (i + 1)), f s) =
        ∫ s in Ioc 0 T, f s := by
    have he := intervalIntegral.sum_integral_adjacent_intervals (f := f) (a := grid T n)
      (n := n + 1) (fun i hi =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (grid_mono hT n (Nat.le_succ _))).mpr
          (hf.mono_set (hsub n i hi)))
    simpa only [intervalIntegral.integral_of_le (grid_mono hT n (Nat.le_succ _)),
      grid_zero, grid_end, intervalIntegral.integral_of_le hT] using he
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsmall : 0 < ε / (V + 1) := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hw) _ hsmall
  filter_upwards [(grid_width_tendsto T).eventually_lt_const hδ] with n hn
  change dist (Q n) J < ε
  rw [Real.dist_eq]
  have hbound : |Q n - J| ≤ (ε / (V + 1)) * V := by
    dsimp only [Q]
    rw [show J = _ from (hsum hwq n).symm, show V = _ from (hsum hq.abs n).symm,
      ← sum_sub_distrib, mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    have hil := mem_range.mp hi
    refine SBM.SelectionIntegratingFactorMesh.abs_forcing_quadrature_error_le
      (hq.mono_set (hsub n i hil)) (hwq.mono_set (hsub n i hil)) ?_
    intro s hs
    rw [hsum hq.abs n]
    apply le_of_lt
    have hs' : s ∈ Icc 0 T := Ioc_subset_Icc_self (hsub n i hil hs)
    have hd : dist (grid T n i) s < δ := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
      exact ((sub_le_sub_right hs.2 _).trans_eq (grid_step T n i)).trans_lt hn
    simpa only [Real.dist_eq] using hu _ (grid_mem hT n hil.le) _ hs' hd
  refine hbound.trans_lt ?_
  have hf : 0 < V + 1 := by linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hf]
  linarith

end SBM.SelectionLatticeScalarGrid
