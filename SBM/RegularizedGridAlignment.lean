import SBM.RegularizedGridReplay
import SBM.ChronologicalReferenceSlot
import SBM.RandomBumpCongruence
import SBM.ShiftedSourceCoordinate

open MeasureTheory Set Filter
open scoped Classical NNReal
open SBM.SelectionSignProjection SBM.SelectionSourceBudget SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- If the proposal policy agrees almost surely whenever the observed
past agrees, replaying a fixed sign history reproduces the reference
field at every fixed site and its chronological control. -/
theorem WhiteNoise.regularizedGridReplay_eq_reference (W : WhiteNoise F)
    {η m D RX R : ℝ} (hη : 0 < η) (hm : 0 < m) (n : ℕ)
    (d : BoundedPredictableField F) (signs : ℕ → Bool)
    {w : ℝ → ℝ} (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1)
    (hR : 0 ≤ R) (hbound : ∀ x y, |sourceBump m x w y| ≤ R)
    (u : Field Ω) (b : ℕ → Field Ω) (replay : ℕ → RegularizedReplayState W η d)
    (hInit : (replay 0).control = fun _ _ _ => 0)
    (refProposal fwdProposal : ∀ i, RegularizedReplayProposal F (sourceGridClock m i) RX)
    (hPolicy : ∀ i < n,
      (∀ t > 0, t ≤ sourceGridClock m i → ∀ y, ∀ᵐ ω ∂P, u ω t y = (replay i).field ω t y) →
      (refProposal i).selected =ᵐ[P] (fwdProposal i).selected ∧
        (refProposal i).center =ᵐ[P] (fwdProposal i).center)
    (hRef : ∀ i < n, let s := sourceGridClock m i
      let hs : 0 ≤ s := by
        induction i with
        | zero => exact le_rfl
        | succ i hi => exact hi.trans (le_add_of_nonneg_right hm.le)
      let p := refProposal i
      let a := signValue (signs i) * tilt D / Real.sqrt m
      ∃ B : ℝ → Ω → ℝ, (∀ ω, Continuous (fun t => B t ω)) ∧
        (∀ t, B t =ᵐ[P] W.walshProcess
          (PredictableL2.ofStartMeasurableBump hs (le_add_of_nonneg_right hm.le) hm p.center_measurable hw hunit) t) ∧
        ∃ Q : RegularizedSelectedReplaySlot W η s m D a d (chronologicalFieldSum b i)
          p.selected (fun ω => sourceBump m (p.center ω) w) B,
          Q.field = u ∧ b i = selectedReplayControl p.selected s m a
            (fun ω => sourceBump m (p.center ω) w) Q.coordinate Q.stopping)
    (hFwd : ∀ i < n, let s := sourceGridClock m i
      let hs : 0 ≤ s := by
        induction i with
        | zero => exact le_rfl
        | succ i hi => exact hi.trans (le_add_of_nonneg_right hm.le)
      let p := fwdProposal i
      let a := signValue (signs i) * tilt D / Real.sqrt m
      ∃ B : ℝ → Ω → ℝ, (∀ ω, Continuous (fun t => B t ω)) ∧
        (∀ t, B t =ᵐ[P] W.walshProcess
          (PredictableL2.ofStartMeasurableBump hs (le_add_of_nonneg_right hm.le) hm p.center_measurable hw hunit) t) ∧
        ∃ Q : RegularizedSelectedReplaySlot W η s m D a d (replay i).control
          p.selected (fun ω => sourceBump m (p.center ω) w) B,
          Q.field = (replay (i + 1)).field ∧
          ∀ ω t y, (replay (i + 1)).control ω t y = (replay i).control ω t y +
            selectedReplayControl p.selected s m a (fun ω => sourceBump m (p.center ω) w)
              Q.coordinate Q.stopping ω t y) :
    ∀ i ≤ n,
      (∀ t > 0, t ≤ sourceGridClock m i → ∀ y, ∀ᵐ ω ∂P, u ω t y = (replay i).field ω t y) ∧
      (∀ᵐ ω ∂P, ∀ r y, chronologicalFieldSum b i ω r y = (replay i).control ω r y) := by
  have hc : Monotone (sourceGridClock m) := by
    apply monotone_nat_of_le_succ
    intro j
    exact le_add_of_nonneg_right hm.le
  have hs₀ (j : ℕ) : 0 ≤ sourceGridClock m j := hc (Nat.zero_le j)
  intro i hi
  induction i with
  | zero =>
    refine ⟨fun t ht ht₀ => ((not_lt_of_ge ht₀) ht).elim, ae_of_all _ fun ω r y => ?_⟩
    rw [hInit]
    simp [chronologicalFieldSum]
  | succ i ih =>
    have hin : i < n := hi
    obtain ⟨hPast, hPrior⟩ := ih hin.le
    obtain ⟨hA, hX⟩ := hPolicy i hin hPast
    obtain ⟨B, hBc, hBe, U, hU, hb⟩ := hRef i hin
    obtain ⟨B', hB'c, hB'e, V, hV, hVb⟩ := hFwd i hin
    have hs := hs₀ i
    have hBB' : ∀ᵐ ω ∂P, EqOn (fun t => B t ω) (fun t => B' t ω)
        (Icc (sourceGridClock m i) (sourceGridClock m i + m)) := by
      apply ae_eqOn_Icc_of_continuousOn (ae_of_all _ fun ω => (hBc ω).continuousOn)
        (ae_of_all _ fun ω => (hB'c ω).continuousOn)
      intro t _
      have h := W.walshProcess_startMeasurableBump_congr hs (le_add_of_nonneg_right hm.le) hm
        (refProposal i).center_measurable (fwdProposal i).center_measurable hX hw hunit t
      exact (hBe t).trans (h.trans (hB'e t).symm)
    have hWgt : (fun ω => sourceBump m ((refProposal i).center ω) w) =ᵐ[P]
        (fun ω => sourceBump m ((fwdProposal i).center ω) w) :=
      hX.mono fun _ h => congrArg (fun x => sourceBump m x w) h
    obtain ⟨_, hField, hControl⟩ := RegularizedSelectedReplaySlot.ae_eq_of_inputs hη hs hm
      (replay i).bound_nonneg (replay i).control_bound hR (fun _ y => hbound _ y) U V
      hPrior hA hWgt (hBB'.mono fun _ h _ => h)
    refine ⟨?_, ?_⟩
    · rw [hU, hV] at hField
      exact hField
    · filter_upwards [hPrior, hControl] with ω h₁ h₂ r y
      rw [chronologicalFieldSum_succ, h₁ r y, hb, hVb ω r y, h₂ r y]

end SBM
