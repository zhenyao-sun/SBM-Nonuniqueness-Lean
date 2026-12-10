import SBM.RegularizedGridReplay

open MeasureTheory Set Filter
open scoped NNReal
open SBM.SelectionSignProjection SBM.SelectionSourceBudget SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

/-- The finite replay history retains the prefix state, its selected
proposal, and the exact one-slot controlled equation. -/
structure RegularizedFiniteReplayHistory (W : WhiteNoise F) (η m D RX : ℝ)
    (hm : 0 < m) (d : BoundedPredictableField F) (w : ℝ → ℝ) (N : ℕ)
    (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1)
    (proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX)
    (U : Signs N → RegularizedReplayState W η d) where
  state : Signs N → ℕ → RegularizedReplayState W η d
  terminal : ∀ e, state e N = U e
  initially_unforced : ∀ e, (state e 0).control = fun _ _ _ => 0
  agrees_before : ∀ e e' i, (∀ j : Fin N, j.val < i → e j = e' j) → state e i = state e' i
  slot : ∀ e (i : Fin N),
    let s := sourceGridClock m i
    let X := state e i
    let Y := state e (i.val + 1)
    let p := proposal i X
    let a := signValue (extendSigns e i) * tilt D / Real.sqrt m
    ∃ B : ℝ → Ω → ℝ, (∀ ω, Continuous (fun t => B t ω)) ∧
      (∀ t, B t =ᵐ[P] W.walshProcess
        (PredictableL2.ofStartMeasurableBump
          (hs := by
            have h : ∀ j, 0 ≤ sourceGridClock m j := by
              intro j
              induction j with
              | zero => exact le_rfl
              | succ j hj => exact hj.trans (le_add_of_nonneg_right hm.le)
            exact h i)
          (le_add_of_nonneg_right hm.le) hm p.center_measurable hw hunit) t) ∧
      ∃ Q : RegularizedSelectedReplaySlot W η s m D a d X.control p.selected
        (fun ω => sourceBump m (p.center ω) w) B,
        Q.field = Y.field ∧
        (∀ ω t y, Y.control ω t y = X.control ω t y +
          selectedReplayControl p.selected s m a (fun ω => sourceBump m (p.center ω) w)
            Q.coordinate Q.stopping ω t y) ∧
        ∀ t > 0, t ≤ s → ∀ y, (fun ω => X.field ω t y) =ᵐ[P] (fun ω => Y.field ω t y)

/-- Restrict a chronological construction to its finite sign array
while keeping the same terminal replay and all slot witnesses. -/
theorem regularizedFiniteReplayHistory_of_infinite (W : WhiteNoise F)
    {η m D RX : ℝ} (hm : 0 < m) (d : BoundedPredictableField F)
    {w : ℝ → ℝ} (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1)
    (N : ℕ)
    (proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX)
    (replay : (ℕ → Bool) → ℕ → RegularizedReplayState W η d)
    (hInit : ∀ signs, (replay signs 0).control = fun _ _ _ => 0)
    (hPrefix : ∀ s t i, (∀ j < i, s j = t j) → replay s i = replay t i)
    (hSlot : ∀ signs i,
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
            (le_add_of_nonneg_right hm.le) hm p.center_measurable hw hunit) t) ∧
        ∃ Q : RegularizedSelectedReplaySlot W η s m D a d U.control p.selected
          (fun ω => sourceBump m (p.center ω) w) B,
          Q.field = V.field ∧
          (∀ ω t y, V.control ω t y = U.control ω t y +
            selectedReplayControl p.selected s m a (fun ω => sourceBump m (p.center ω) w)
              Q.coordinate Q.stopping ω t y) ∧
          (∀ t > 0, t ≤ s → ∀ y, ∀ᵐ ω ∂P, U.field ω t y = V.field ω t y)) :
    ∃ H : RegularizedFiniteReplayHistory W η m D RX hm d w N hw hunit proposal
      (fun e => replay (extendSigns e) N), H.state = fun e => replay (extendSigns e) := by
  let state (e : Signs N) := replay (extendSigns e)
  refine ⟨⟨state, fun _ => rfl, fun e => hInit _, ?_, ?_⟩, rfl⟩
  · intro e e' i he
    apply hPrefix
    intro j hj
    by_cases hjN : j < N
    · simpa only [extendSigns, dif_pos hjN] using he ⟨j, hjN⟩ hj
    · simp only [extendSigns, dif_neg hjN]
  · intro e i
    exact hSlot (extendSigns e) i

end SBM
