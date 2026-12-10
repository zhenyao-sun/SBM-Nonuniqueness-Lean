import SBM.SelectionLimit
import SBM.Statement

open MeasureTheory Set Filter
open scoped Topology

namespace SBM.SelectionLimit

private theorem tempered_weight_one_bounded (v : ℝ → ℝ → ℝ) (hv : SBM.TemperedPath v)
    (t : Ici (0 : ℝ)) : BddAbove (range fun x => Real.exp (-|x|) * |v t x|) := by
  have hw := hv.2.1 t t.property 1 zero_lt_one
  change BddAbove (range fun x => Real.exp (-(1 : ℝ) * |x|) * |v t x|) at hw
  simpa only [neg_mul, one_mul] using hw

/-- The weight-one image of a tempered path is continuous into the
supremum-norm profile space. -/
noncomputable def temperedWeightedPath (v : ℝ → ℝ → ℝ) (hv : SBM.TemperedPath v) :
    C(Ici (0 : ℝ), WeightedProfile) := by
  let f (t : Ici (0 : ℝ)) := weightedProfile (v t) (hv.1 t t.property)
    (tempered_weight_one_bounded v hv t)
  refine ⟨f, continuous_iff_continuousAt.mpr fun t => ?_⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hv.2.2 t t.property 1 zero_lt_one (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hs' : |(s : ℝ) - (t : ℝ)| < δ := by simpa [Real.dist_eq] using hs
  refine lt_of_le_of_lt ?_ (show ε / 2 < ε by linarith)
  dsimp only [f]
  rw [weightedProfile_dist_le_iff _ _ _ _ _ _ (by positivity)]
  intro x
  simpa [SBM.weight] using h s s.property hs' x

theorem fieldValue_temperedWeightedPath (v : ℝ → ℝ → ℝ) (hv : SBM.TemperedPath v)
    (hn : ∀ t ≥ 0, ∀ x, 0 ≤ v t x) (t : Ici (0 : ℝ)) (x : ℝ) :
    fieldValue (temperedWeightedPath v hv t) x = v t x :=
  fieldValue_weightedProfile (v t) (hv.1 t t.property)
    (tempered_weight_one_bounded v hv t) (hn t t.property) x

/-- Restriction of a continuous path to finitely many evaluation times. -/
def restrictGrid {T : Type*} [TopologicalSpace T] {n : ℕ}
    (times : Fin n → T) (u : C(T, WeightedProfile)) : FieldGrid n :=
  fun j => u (times j)

theorem continuous_restrictGrid {T : Type*} [TopologicalSpace T] {n : ℕ}
    (times : Fin n → T) :
    Continuous (restrictGrid times : C(T, WeightedProfile) → FieldGrid n) :=
  continuous_pi fun j => continuous_eval_const (times j)

/-- Use the archived grid as the evaluation times on a nonnegative time path. -/
def proposalTimes (n : ℕ) {m : ℝ} (hm : 0 ≤ m) (j : Fin n) : Ici (0 : ℝ) :=
  ⟨SBM.SelectionPacking.gridTime m j, by
    change 0 ≤ SBM.SelectionPacking.gridTime m j
    unfold SBM.SelectionPacking.gridTime
    positivity⟩

/-- Weak convergence of continuous path laws gives weak convergence of
their finite-grid restrictions. Equip the grid with its Borel σ-algebra. -/
theorem restrictGrid_law_tendsto {T : Type*} [TopologicalSpace T] {n : ℕ}
    (times : Fin n → T) [MeasurableSpace C(T, WeightedProfile)]
    [OpensMeasurableSpace C(T, WeightedProfile)] [MeasurableSpace (FieldGrid n)]
    [BorelSpace (FieldGrid n)] {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure C(T, WeightedProfile)}
    {μ : ProbabilityMeasure C(T, WeightedProfile)} (h : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i => (μs i).map (continuous_restrictGrid times).measurable.aemeasurable) l
      (𝓝 (μ.map (continuous_restrictGrid times).measurable.aemeasurable)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ h (continuous_restrictGrid times)

end SBM.SelectionLimit
