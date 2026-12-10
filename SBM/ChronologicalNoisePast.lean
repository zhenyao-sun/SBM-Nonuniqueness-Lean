import SBM.ChronologicalDriftEnergy
import SBM.ShiftedWalshFiniteSum
import SBM.ChronologicalSourceDensity

open MeasureTheory Set Filter
open scoped BigOperators

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Shifted rectangle observations through a slot's start depend
only on the preceding drift choices. -/
theorem WhiteNoise.shiftedRectangle_eq_of_agree_past (W : WhiteNoise F)
    (clock : ℕ → ℝ) (hClock : Monotone clock) (n i : ℕ)
    (a b : ℕ → PredictableL2 F)
    (ha : ∀ j < n, ∀ z, z.2.1 ∉ Ioc (clock j) (clock (j + 1)) → (a j).val z = 0)
    (hb : ∀ j < n, ∀ z, z.2.1 ∉ Ioc (clock j) (clock (j + 1)) → (b j).val z = 0)
    (he : ∀ j < i, a j = b j) (r : Rectangle) (hr : r.stop ≤ clock i) :
    W.shiftedWalshValue (PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) a) r.predictableIndicator =
      W.shiftedWalshValue (PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) b) r.predictableIndicator := by
  funext ω
  unfold WhiteNoise.shiftedWalshValue
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro p
  by_cases hp : p ∈ r.region
  · have hPast : p.1 ≤ clock i := hp.1.2.trans hr
    change (∑ j ∈ Finset.range n, (1 : ℝ) * (a j).val (ω, p)) * r.predictableIndicator.val (ω, p) =
      (∑ j ∈ Finset.range n, (1 : ℝ) * (b j).val (ω, p)) * r.predictableIndicator.val (ω, p)
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hj' : j < i
    · rw [he j hj']
    · have hNo : p.1 ∉ Ioc (clock j) (clock (j + 1)) :=
        fun h => ((hPast.trans (hClock (le_of_not_gt hj'))).not_gt) h.1
      rw [ha j (Finset.mem_range.mp hj) _ hNo, hb j (Finset.mem_range.mp hj) _ hNo]
  · have hzero : (r.predictableIndicator (F := F)).val (ω, p) = 0 := by
      rw [r.predictableIndicator_val, indicator_of_notMem hp]
    simp only [hzero, mul_zero]

end SBM
