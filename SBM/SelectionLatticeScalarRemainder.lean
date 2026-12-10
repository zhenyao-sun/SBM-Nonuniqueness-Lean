import SBM.SelectionLatticeScalarGrid
import SBM.SelectionLatticeNegativePartMesh
import SBM.SelectionSignedProductLimit
import SBM.SelectionSignedMeshEnergy

namespace SBM.SelectionLatticeScalarGrid

open MeasureTheory Filter Finset Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The finite maximum of the absolute increments of the scalar path and
its martingale part. This observable vanishes as the grid is refined. -/
noncomputable def meshOsc (T : ℝ) (X M : ℝ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (range (n + 1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ n)⟩ fun i =>
    |X (grid T n (i + 1)) ω - X (grid T n i) ω| +
      |M (grid T n (i + 1)) ω - M (grid T n i) ω|

theorem meshOsc_measurable (T : ℝ) (X M : ℝ → Ω → ℝ)
    (hX : ∀ t ∈ Icc 0 T, Measurable (X t)) (hM : ∀ t ∈ Icc 0 T, Measurable (M t))
    (hT : 0 ≤ T) (n : ℕ) : Measurable (meshOsc T X M n) := by
  classical
  refine Finset.measurable_range_sup'' (n := n) (f := fun i (ω : Ω) => |X (grid T n (i + 1)) ω - X (grid T n i) ω| + |M (grid T n (i + 1)) ω - M (grid T n i) ω|) ?_
  intro i hi
  have ha := grid_mem hT n (hi.trans (Nat.le_succ _))
  have hb := grid_mem hT n (Nat.succ_le_succ hi)
  exact ((hX _ hb).sub (hX _ ha)).abs.add (((hM _ hb).sub (hM _ ha)).abs)

omit [MeasurableSpace Ω] in
theorem meshOsc_le {T K R : ℝ} (hT : 0 ≤ T) (X M : ℝ → Ω → ℝ)
    (ω : Ω) (hX : ∀ t ∈ Icc 0 T, |X t ω| ≤ K) (hM : ∀ t ∈ Icc 0 T, |M t ω| ≤ R)
    (n : ℕ) : |meshOsc T X M n ω| ≤ 2 * K + 2 * R := by
  have h₀ : 0 ≤ meshOsc T X M n ω :=
    (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
      (le_sup' (f := fun i => |X (grid T n (i + 1)) ω - X (grid T n i) ω| +
        |M (grid T n (i + 1)) ω - M (grid T n i) ω|) (mem_range.mpr (Nat.zero_lt_succ n)))
  rw [abs_of_nonneg h₀]
  apply sup'_le
  intro i hi
  have ha := grid_mem hT n (mem_range.mp hi).le
  have hb := grid_mem hT n (mem_range.mp hi)
  have hx := (abs_sub (X (grid T n (i + 1)) ω) _).trans (add_le_add (hX _ hb) (hX _ ha))
  have hm := (abs_sub (M (grid T n (i + 1)) ω) _).trans (add_le_add (hM _ hb) (hM _ ha))
  linarith only [hx, hm]

omit [MeasurableSpace Ω] in
theorem meshOsc_cell_le (T : ℝ) (X M : ℝ → Ω → ℝ) (n i : ℕ) (hi : i < n + 1) (ω : Ω) :
    |X (grid T n (i + 1)) ω - X (grid T n i) ω| ≤ meshOsc T X M n ω ∧
      |M (grid T n (i + 1)) ω - M (grid T n i) ω| ≤ meshOsc T X M n ω := by
  have h := le_sup' (f := fun i => |X (grid T n (i + 1)) ω - X (grid T n i) ω| +
    |M (grid T n (i + 1)) ω - M (grid T n i) ω|) (mem_range.mpr hi)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h,
    (le_add_of_nonneg_left (abs_nonneg _)).trans h⟩

omit [MeasurableSpace Ω] in
theorem meshOsc_tendsto {T : ℝ} (hT : 0 ≤ T) (X M : ℝ → Ω → ℝ) (ω : Ω)
    (hX : ContinuousOn (fun t => X t ω) (Icc 0 T))
    (hM : ContinuousOn (fun t => M t ω) (Icc 0 T)) :
    Tendsto (fun n => meshOsc T X M n ω) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δX, hδX, hUX⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hX) (ε / 2) (by positivity)
  obtain ⟨δM, hδM, hUM⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hM) (ε / 2) (by positivity)
  filter_upwards [(grid_width_tendsto T).eventually_lt_const hδX,
    (grid_width_tendsto T).eventually_lt_const hδM] with n hnX hnM
  have h₀ := (abs_nonneg (M (grid T n 1) ω - M (grid T n 0) ω)).trans
    (meshOsc_cell_le T X M n 0 (Nat.zero_lt_succ _) ω).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]
  classical
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' (f := fun i =>
    |X (grid T n (i + 1)) ω - X (grid T n i) ω| +
      |M (grid T n (i + 1)) ω - M (grid T n i) ω|) ⟨0, mem_range.mpr (Nat.zero_lt_succ n)⟩
  have ha := grid_mem hT n (mem_range.mp hi).le
  have hb := grid_mem hT n (mem_range.mp hi)
  have hdist : dist (grid T n (i + 1)) (grid T n i) = T / ((n : ℝ) + 1) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (grid_mono hT n (Nat.le_succ _))), grid_step]
  have hx := hUX _ hb _ ha (hdist.trans_lt hnX)
  have hm := hUM _ hb _ ha (hdist.trans_lt hnM)
  rw [Real.dist_eq] at hx hm
  change ((range (n + 1)).sup' _ fun i => _) < ε
  rw [he]
  linarith only [hx, hm]

end SBM.SelectionLatticeScalarGrid
