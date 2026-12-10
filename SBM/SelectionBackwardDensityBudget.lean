import SBM.SelectionBackwardStoppedCompensation
import SBM.SelectionStoppedMeshModulus

open MeasureTheory Set Filter

namespace SBM.SelectionBackwardDensityBudget

open SBM.SelectionBackwardStoppedCompensation SBM.SelectionStoppedMeshModulus

/-- A density dominated up to the stopping time yields the exact cell budget
for the stopped compensators. Domination outside the stopped time is unnecessary. -/
theorem stopped_primitive_cell_budget {T s t τ K : ℝ} {a c : ℝ → ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hτ : 0 ≤ τ) (hK : 0 ≤ K)
    (ha : Measurable a) (hc : Measurable c)
    (haI : IntervalIntegrable a volume 0 T) (hcI : IntervalIntegrable c volume 0 T)
    (hbound : ∀ᵐ r ∂volume.restrict (Ioc 0 T), r ≤ τ →
      a r ∈ Icc 0 K ∧ |c r| ≤ K) :
    ((∫ r in 0..min t τ, a r)-(∫ r in 0..min s τ, a r)) ∈ Icc 0 (K*(t-s)) ∧
    |(∫ r in 0..min t τ, c r)-(∫ r in 0..min s τ, c r)| ≤ K*(t-s) := by
  rw [stopped_primitive_sub_eq_integral_on haI hs hst ht hτ,
    stopped_primitive_sub_eq_integral_on hcI hs hst ht hτ]
  refine bracket_cell_budget hst (ha.indicator measurableSet_Iic) (hc.indicator measurableSet_Iic) ?_
  have h := hbound.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hs ht) le_rfl))
  filter_upwards [h] with r hr
  by_cases hrt : r ≤ τ
  · simpa only [indicator_of_mem (show r ∈ Iic τ from hrt)] using hr hrt
  · simp only [indicator_of_notMem (show r ∉ Iic τ from hrt),abs_zero]
    exact ⟨⟨le_rfl,hK⟩,hK⟩

end SBM.SelectionBackwardDensityBudget
