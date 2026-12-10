import SBM.RegularizedReplayState
import SBM.ReferenceGridSignExperiment
import SBM.RegularizedSelectedReplaySlot

open MeasureTheory Set Filter
open scoped NNReal Classical
open SBM.SelectionSignProjection SBM.SelectionSourceBudget SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

/-- A proposal that can be computed from the replay history at the
stated time. This includes the rejection event and sampled center. -/
structure RegularizedReplayProposal (F : StochasticBasis Ω P) (s RX : ℝ) where
  selected : Set Ω
  selected_measurable : MeasurableSet[F.filtration s] selected
  center : Ω → ℝ
  center_measurable : Measurable[F.filtration s] center
  center_bound : ∀ ω, |center ω| ≤ RX

/-- Once an observation lies in the past of a source slot, later
chronological replay steps preserve it. -/
theorem regularizedGridReplay_ae_at_prefix {W : WhiteNoise F} {η m : ℝ} (hm : 0 ≤ m)
    {d : BoundedPredictableField F} (U : ℕ → RegularizedReplayState W η d)
    (hStep : ∀ i, ∀ t > 0, t ≤ sourceGridClock m i → ∀ x,
      ∀ᵐ ω ∂P, (U i).field ω t x = (U (i + 1)).field ω t x)
    {i j : ℕ} (hij : i ≤ j) (t : ℝ) (ht : 0 < t) (hti : t ≤ sourceGridClock m i) (x : ℝ) :
    (fun ω => (U i).field ω t x) =ᵐ[P] (fun ω => (U j).field ω t x) := by
  have hc : Monotone (sourceGridClock m) := by
    apply monotone_nat_of_le_succ
    intro i
    exact le_add_of_nonneg_right hm
  induction j, hij using Nat.le_induction with
  | base => exact EventuallyEq.rfl
  | succ j hij ih => exact ih.trans (hStep j t ht (hti.trans (hc hij)) x)

set_option maxHeartbeats 850000 in
/-- A start-measurable proposal policy can be replayed through any
finite signed grid using a single fixed white noise. In particular,
all earlier fields and proposal decisions depend only on the
preceding signs, and adding a later control leaves fields at earlier
fixed observations unchanged. -/
theorem WhiteNoise.exists_regularizedGridReplay (W : WhiteNoise F)
    {η m D R Rw RX : ℝ} (hη : 0 < η) (hm : 0 < m) (d : BoundedPredictableField F)
    {w : ℝ → ℝ} {Lw : ℝ≥0} (hL : LipschitzWith Lw w) (hR : 0 ≤ R)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw)
    (proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX) :
    ∃ replay : (ℕ → Bool) → ℕ → RegularizedReplayState W η d,
      (∀ signs, (replay signs 0).control = fun _ _ _ => 0) ∧
      (∀ s t i, (∀ j < i, s j = t j) → replay s i = replay t i) ∧
      ∀ signs i,
        let s := sourceGridClock m i
        let U := replay signs i
        let V := replay signs (i + 1)
        let p := proposal i U
        let a := signValue (signs i) * tilt D / Real.sqrt m
        ∃ B : ℝ → Ω → ℝ, (∀ ω, Continuous (fun t => B t ω)) ∧
          (∀ t, B t =ᵐ[P] W.walshProcess
            (PredictableL2.ofStartMeasurableBump
              (hs := by
                induction i with
                | zero => exact le_rfl
                | succ i hi => exact hi.trans (le_add_of_nonneg_right hm.le))
              (le_add_of_nonneg_right hm.le) hm p.center_measurable hL.continuous.measurable hunit) t) ∧
          ∃ Q : RegularizedSelectedReplaySlot W η s m D a d U.control p.selected
              (fun ω => sourceBump m (p.center ω) w) B,
            Q.field = V.field ∧
            (∀ ω t y, V.control ω t y = U.control ω t y +
              selectedReplayControl p.selected s m a (fun ω => sourceBump m (p.center ω) w)
                Q.coordinate Q.stopping ω t y) ∧
            (∀ t > 0, t ≤ s → ∀ y, ∀ᵐ ω ∂P, U.field ω t y = V.field ω t y) := by
  classical
  obtain ⟨start, hstart⟩ := W.exists_regularizedReplayStart hη d
  have hc : Monotone (sourceGridClock m) := by
    apply monotone_nat_of_le_succ
    intro i
    exact le_add_of_nonneg_right hm.le
  have hs (i : ℕ) : 0 ≤ sourceGridClock m i := hc (Nat.zero_le i)
  have hstep (i : ℕ) (U : RegularizedReplayState W η d) (e : Bool) :=
    U.exists_selected_step (a := signValue e * tilt D / Real.sqrt m) (D := D) hη (hs i) hm
      (proposal i U).selected_measurable (proposal i U).center_measurable
      (proposal i U).center_bound hL hR hw₀ hunit hRw hwb
  choose step b τ B C H hControl hField hτ hτb hBc hBe hCc hCe hHi hH hτH hb using hstep
  refine ⟨replayPrefix step start, fun _ => hstart, ?_, ?_⟩
  · intro s t i hi
    exact replayPrefix_eq_of_agree step start hi
  · intro signs i s U V p a
    let e := signs i
    have hControlEq (ω : Ω) (t y : ℝ) : V.control ω t y = U.control ω t y +
        selectedReplayControl p.selected s m a (fun ω => sourceBump m (p.center ω) w)
          (C i U e) (τ i U e) ω t y := by
      change (step i U e).control ω t y = _
      rw [hControl i U e ω t y, hb i U e ω t y]
      rfl
    have he : V.control = fun ω t y => U.control ω t y +
        selectedReplayControl p.selected s m a (fun ω => sourceBump m (p.center ω) w)
          (C i U e) (τ i U e) ω t y :=
      funext fun ω => funext fun t => funext fun y => hControlEq ω t y
    let Q : RegularizedSelectedReplaySlot W η s m D a d U.control p.selected
        (fun ω => sourceBump m (p.center ω) w) (B i U e) :=
      { coordinate := C i U e
        field := V.field
        rate := H i U e
        stopping := τ i U e
        stopping_time := hτ i U e
        stopping_mem := hτb i U e
        stopping_spec := hτH i U e
        coordinate_continuous := hCc i U e
        coordinate_equation := ae_of_all _ fun ω _ t ht =>
          hCe i U e ω t ⟨ht.1, ht.2.trans (hτb i U e ω).2⟩
        rate_integrable := hHi i U e
        rate_formula := hH i U e
        control_predictable := by simpa only [he] using V.control_predictable
        field_predictable := V.field_predictable
        moment_bound := by
          obtain ⟨M, _, hM⟩ := V.moments (s + m)
          exact ⟨M, hM⟩
        mild := fun t ht _ y => by simpa only [he] using V.mild t ht y }
    exact ⟨B i U e, hBc i U e, hBe i U e, Q, rfl, hControlEq, hField i U e⟩

end SBM
