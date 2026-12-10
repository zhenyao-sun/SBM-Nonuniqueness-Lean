import SBM.RegularizedSelectedReplaySlot

open MeasureTheory Set Filter
open scoped BigOperators Classical
open SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The multiplier accumulated before the next slot. -/
noncomputable def chronologicalFieldSum {Ω : Type} (b : ℕ → Field Ω) (n : ℕ) : Field Ω :=
  fun ω r y => ∑ j ∈ Finset.range n, b j ω r y

theorem chronologicalFieldSum_succ {Ω : Type} (b : ℕ → Field Ω) (n : ℕ)
    (ω : Ω) (r y : ℝ) :
    chronologicalFieldSum b (n + 1) ω r y = chronologicalFieldSum b n ω r y + b n ω r y :=
  Finset.sum_range_succ (fun j => b j ω r y) n

/-- No later source contributes to an observation through a given
grid boundary. -/
theorem chronologicalFieldSum_eq_prefix {Ω : Type} (clock : ℕ → ℝ) (hc : Monotone clock)
    (b : ℕ → Field Ω) {j n : ℕ} (hjn : j ≤ n)
    (hsupp : ∀ i < n, ∀ ω r y, r ≤ clock i → b i ω r y = 0)
    (ω : Ω) {r : ℝ} (hr : r ≤ clock j) (y : ℝ) :
    chronologicalFieldSum b n ω r y = chronologicalFieldSum b j ω r y := by
  unfold chronologicalFieldSum
  symm
  apply Finset.sum_subset (Finset.range_mono hjn)
  intro i hin hij
  exact hsupp i (Finset.mem_range.mp hin) ω r y
    (hr.trans (hc (le_of_not_gt fun h => hij (Finset.mem_range.mpr h))))

/-- A globally controlled reference field provides the exact local
trace on any of its selected slots, with the preceding source
multipliers as the prior control. -/
theorem WhiteNoise.exists_chronologicalReferenceSlot (W : WhiteNoise F)
    (clock : ℕ → ℝ) (hc : Monotone clock) (b : ℕ → Field Ω) {i n : ℕ} (hi : i < n)
    {m D a η : ℝ} (hstep : clock (i + 1) = clock i + m)
    (d : BoundedPredictableField F) (A : Set Ω) (w : Ω → ℝ → ℝ)
    (B Y : ℝ → Ω → ℝ) (G : Ω → ℝ → ℝ) (u : Field Ω) (τ : Ω → ℝ)
    (hτ : IsStoppingTime F.filtration τ)
    (hτb : ∀ ω, τ ω ∈ Icc (clock i) (clock i + m))
    (hτs : ∀ᵐ ω ∂P, τ ω = sourceStopTime m (clock i) D (fun t => Y t ω) (G ω))
    (hYc : ∀ ω, ContinuousOn (fun t => Y t ω) (Icc (clock i) (clock i + m)))
    (hYe : ∀ᵐ ω ∂P, ω ∈ A → ∀ t ∈ Icc (clock i) (τ ω),
      Y t ω = B t ω + ∫ r in clock i..t, clippedTiltDrift a (Y r ω))
    (hGi : ∀ ω, IntervalIntegrable (G ω) volume (clock i) (clock i + m))
    (hG : ∀ᵐ ω ∂P, ∀ r, G ω r = ∫ y, w ω y * regularizedCoeff η (u ω r y))
    (hbm : ∀ j < n, Measurable[F.predictable] (fun z : Ω × SpaceTime => b j z.1 z.2.1 z.2.2))
    (hbi : b i = selectedReplayControl A (clock i) m a w Y τ)
    (hsupp : ∀ j < n, ∀ ω r y, r ≤ clock j → b j ω r y = 0)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hU : ∃ M : ℝ, ∀ p : SpaceTime, p.1 ≤ clock i + m →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hM : ∀ t > 0, ∀ y, ControlledMildAt W η d (chronologicalFieldSum b n) u t y) :
    ∃ V : RegularizedSelectedReplaySlot W η (clock i) m D a d (chronologicalFieldSum b i) A w B,
      V.field = u ∧ V.coordinate = Y ∧ V.stopping = τ := by
  have hEq : (fun ω r y => chronologicalFieldSum b i ω r y +
      selectedReplayControl A (clock i) m a w Y τ ω r y) = chronologicalFieldSum b (i + 1) := by
    funext ω r y
    rw [chronologicalFieldSum_succ, hbi]
  refine ⟨
    { coordinate := Y
      field := u
      rate := G
      stopping := τ
      stopping_time := hτ
      stopping_mem := hτb
      stopping_spec := hτs
      coordinate_continuous := hYc
      coordinate_equation := hYe
      rate_integrable := hGi
      rate_formula := hG
      field_predictable := hu
      moment_bound := hU
      control_predictable := ?_
      mild := ?_ }, rfl, rfl, rfl⟩
  · change Measurable[F.predictable] (fun z : Ω × SpaceTime =>
      (fun ω r y => chronologicalFieldSum b i ω r y +
        selectedReplayControl A (clock i) m a w Y τ ω r y) z.1 z.2.1 z.2.2)
    rw [hEq]
    exact Finset.measurable_sum _ fun j hj =>
      hbm j ((Finset.mem_range.mp hj).trans_le hi)
  · intro t ht htT y
    rw [hEq]
    apply (hM t ht y).congr_control_before_ae
    exact ae_of_all _ fun ω => ae_of_all _ fun p _ hp =>
      chronologicalFieldSum_eq_prefix clock hc b hi hsupp ω
        (hp.le.trans (htT.trans_eq hstep.symm)) p.2

end SBM
