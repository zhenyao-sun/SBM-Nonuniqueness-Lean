import SBM.RegularizedReplayPrefixNonnegative
import SBM.RegularizedProposalPolicy

open MeasureTheory Filter Set
open scoped NNReal
open SBM.SelectionSignProjection SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {N : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs N → RegularizedReplayState W η d}

/-- Every fixed-sign prefix agrees with its terminal replay at all
fixed observations through the prefix boundary. -/
theorem field_ae_eq_through_terminal
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w N hw hunit proposal U)
    (e : Signs N) {i : ℕ} (hi : i ≤ N) {r : ℝ} (hr : 0 < r)
    (hrs : r ≤ sourceGridClock m i) (x : ℝ) :
    (fun ω => (H.state e i).field ω r x) =ᵐ[P] fun ω => (U e).field ω r x := by
  have hc : Monotone (sourceGridClock m) :=
    monotone_nat_of_le_succ fun k => le_add_of_nonneg_right hm.le
  have he (j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
      (fun ω => (H.state e i).field ω r x) =ᵐ[P]
        fun ω => (H.state e j).field ω r x := by
    revert hj
    induction j, hij using Nat.le_induction with
    | base => intro _; exact EventuallyEq.rfl
    | succ j hij ih =>
        intro hj
        obtain ⟨_, _, _, _, _, _, h⟩ := H.slot e ⟨j, Nat.lt_of_succ_le hj⟩
        exact (ih (Nat.le_of_succ_le hj)).trans (h r hr (hrs.trans (hc hij)) x)
  rw [← H.terminal e]
  exact he N hi le_rfl

/-- On the original time-space coordinates the terminal replay
source in a slot vanishes outside that slot's selected bump. -/
theorem terminal_source_zero_outside_slot_bump
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w N hw hunit proposal U)
    (e : Signs N) (i : Fin N) {R : ℝ} (hw₀ : ∀ y, R < |y| → w y = 0)
    (ω : Ω) {r : ℝ} (hr : r ∈ Ioc (sourceGridClock m i) (sourceGridClock m (i.val + 1)))
    (x : ℝ)
    (hOff : ω ∉ (proposal i (H.state e i)).selected ∨
      R * Real.sqrt m < |x - (proposal i (H.state e i)).center ω|) :
    (U e).source ω r x = 0 := by
  obtain ⟨_, _, _, Q, _, hControl, _⟩ := H.slot e i
  have hCtrl : (U e).control ω r x = (H.state e (i.val + 1)).control ω r x := by
    rw [← H.terminal e]
    exact H.control_eq_through_prefix e i.isLt le_rfl ω hr.2 x
  have hOld := H.control_zero_after e i i.isLt.le ω r x hr.1
  unfold RegularizedReplayState.source regularizedDriftSource
  rw [hCtrl, hControl, hOld, zero_add]
  rcases hOff with h | h
  · rw [show selectedReplayControl _ _ _ _ _ _ _ ω r x = 0 from if_neg (fun h' => h h'.1)]
    exact zero_mul _
  · have hs := Real.sqrt_pos.mpr hm
    have hb : R < |(x - (proposal i (H.state e i)).center ω) / Real.sqrt m| := by
      rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs]
      exact h
    unfold selectedReplayControl
    split
    · have hBump : sourceBump m ((proposal i (H.state e i)).center ω) w x = 0 := by
        unfold sourceBump
        rw [hw₀ _ hb, mul_zero]
      simpa only [hBump, mul_zero, zero_mul]
    · exact zero_mul _

/-- The selected centers actually used by the chronological replay
coincide with the proposals read from the whole terminal history at
their observation times. -/
theorem selected_proposals_ae_eq_terminal
    (p : SelectionSampler.ProposalParameters) (schedule : RegularizedProposalSchedule)
    (β K : ℝ) (n : ℕ)
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ i, Measurable[F.filtration 0] (uniform i))
    (H : RegularizedFiniteReplayHistory W η p.mesh D 1 p.mesh_pos d w N hw hunit
      (fun i V => p.regularizedProposal schedule β K n V.field V.field_predictable uniform hUniform i) U)
    (e : Signs N) (i : Fin N) :
    let past := H.state e i
    let q := p.regularizedProposal schedule β K n past.field past.field_predictable uniform hUniform i
    let qFinal := p.regularizedProposal schedule β K n (U e).field (U e).field_predictable uniform hUniform i
    q.selected =ᵐ[P] qFinal.selected ∧ q.center =ᵐ[P] qFinal.center := by
  exact p.regularizedProposal_congr_history schedule β K n i
    (H.state e i).field_predictable (U e).field_predictable uniform hUniform
    (fun _ ht hti x => H.field_ae_eq_through_terminal e i.isLt.le ht hti x)

end SBM.RegularizedFiniteReplayHistory
