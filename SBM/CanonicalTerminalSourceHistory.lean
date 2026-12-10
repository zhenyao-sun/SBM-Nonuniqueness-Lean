import SBM.ReplaySlotSourcePiece
import SBM.RegularizedReplayPacking

open MeasureTheory Set Filter Finset
open SBM.SelectionSourceBudget SBM.SelectionPacking SBM.SelectionSampler
open SBM.SelectionSignProjection

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η D : ℝ} {w : ℝ → ℝ} {slots : ℕ} {hw : Measurable w}
variable {hunit : (∫ y, w y ^ 2) = 1} {d : BoundedPredictableField F}
variable {U : Signs slots → RegularizedReplayState W η d}

set_option maxHeartbeats 1500000 in
/-- The two-dimensional source-budget history is the actual terminal
replay restricted to its selected construction intervals. -/
theorem exists_terminal_source_history
    (p : ProposalParameters) (schedule : RegularizedProposalSchedule) (β K : ℝ) (n : ℕ)
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (H : RegularizedFiniteReplayHistory W η p.mesh D 1 p.mesh_pos d w slots hw hunit
      (fun i V => p.regularizedProposal schedule β K n V.field V.field_predictable uniform hUniform i) U)
    (hSlot : ∀ j < n, schedule.slot j < slots)
    (hClock : ∀ j, sourceGridClock p.mesh (schedule.slot j) = gridTime p.mesh j)
    (hη : 0 ≤ η) (hD : 0 < D) (hw₀ : ∀ y, 0 ≤ w y) (hwR : ∀ y, 2 < |y| → w y = 0)
    (e : Signs slots) (i : Fin n)
    (hVar : ∀ j : Fin slots, ∀ᵐ ω ∂P, signValue (e j) *
        (∫ r in sourceGridClock p.mesh j..sourceGridClock p.mesh j+p.mesh,
          ∫ x, (U e).source ω r x) ≤ p.mesh) :
    let past (j : ℕ) := p.regularizedProposal schedule β K n (H.state e (schedule.slot j)).field
      (H.state e (schedule.slot j)).field_predictable uniform hUniform (schedule.slot j)
    ∀ᵐ ω ∂P, ω ∈ (past i).selected →
    ∃ H' : History p.mesh β K n i,
      (∀ j < n, H'.centers j = (past j).center ω) ∧
      (∀ j < n, j ∈ H'.selected ↔ ω ∈ (past j).selected) ∧
      (∀ j z, H'.piece j z =
        (Ioc (gridTime p.mesh j) (gridTime p.mesh j + p.mesh) ×ˢ (univ : Set ℝ)).indicator
          (fun y : SpaceTime => (U e).source ω y.1 y.2)
          (originalCoordinates p.mesh H'.centers i z)) := by
  classical
  intro past
  let q (j : ℕ) := p.regularizedProposal schedule β K n (U e).field
    (U e).field_predictable uniform hUniform (schedule.slot j)
  let lift (j : Fin n) : Fin slots := ⟨schedule.slot j, hSlot j j.isLt⟩
  have hAgree : ∀ᵐ ω ∂P, ∀ j : Fin n,
      (ω ∈ (past j).selected ↔ ω ∈ (q j).selected) ∧ (past j).center ω = (q j).center ω := by
    apply ae_all_iff.2
    intro j
    obtain ⟨hS,hX⟩ := selected_proposals_ae_eq_terminal p schedule β K n uniform hUniform H e (lift j)
    filter_upwards [hS,hX] with a ha hb
    exact ⟨Iff.of_eq ha,hb⟩
  have hB : ∀ᵐ ω ∂P, ∀ j : Fin slots, signValue (e j) *
        (∫ r in sourceGridClock p.mesh j..sourceGridClock p.mesh j+p.mesh,
          ∫ x, (U e).source ω r x) ≤ p.mesh := ae_all_iff.2 hVar
  have hI := ((U e).integrableSource_of_support hη (H.terminal_control_support hwR e)).2
  filter_upwards [hAgree,hB,hI] with ω hA hV hInt
  intro hi
  let x (j : ℕ) := (q j).center ω
  let active := (range n).filter (fun j => ω ∈ (q j).selected)
  have hPacked : ∀ a ∈ active, (∑ b ∈ active.filter (· < a), p.mesh * gridDistance p.mesh x a b ^ (-β)) ≤ K :=
    p.terminal_selected_packing schedule β K n (U e).field (U e).field_predictable uniform hUniform ω
  have hSel : i.val ∈ active := Finset.mem_filter.2 ⟨mem_range.2 i.isLt,(hA i).1.mp hi⟩
  let piece (j : ℕ) := (Ioc (gridTime p.mesh j) (gridTime p.mesh j + p.mesh) ×ˢ (univ : Set ℝ)).indicator
    (fun y : SpaceTime => (U e).source ω y.1 y.2)
  have hPiece (j : ℕ) (hj : j ∈ active) :
      Integrable (piece j) sourceVolume ∧
      (∀ z ∉ originalSlot p.mesh x j, piece j z = 0) ∧
      (∫ r in gridTime p.mesh j..gridTime p.mesh j + p.mesh, ∫ y, |piece j (r,y)|) ≤ p.mesh := by
    have hlt := mem_range.mp (Finset.mem_filter.mp hj).1
    let j' : Fin n := ⟨j,hlt⟩
    have hT : sourceGridClock p.mesh (lift j') = gridTime p.mesh j := hClock j
    have hX : ((past j).center ω) = x j := (hA j').2
    have hp := H.terminal_slot_piece hD hw₀ hwR e ω hInt (lift j') (hV (lift j'))
    dsimp only at hp
    change Integrable _ _ ∧ (∀ z ∉ Icc (sourceGridClock p.mesh (lift j'))
      (sourceGridClock p.mesh (lift j') + p.mesh) ×ˢ
        Icc ((past j).center ω - 2*Real.sqrt p.mesh) ((past j).center ω + 2*Real.sqrt p.mesh), _) ∧ _
      at hp
    simpa only [hT,hX,piece,originalSlot] using hp
  let H' := History.ofOriginal x active (fun _ hj => (Finset.mem_filter.mp hj).1) hSel hPacked piece
    (fun j hj => (hPiece j hj).1) (fun j hj => (hPiece j hj).2.1) (fun j hj => (hPiece j hj).2.2)
  refine ⟨H',fun j hj => (hA ⟨j,hj⟩).2.symm,?_,fun j z => rfl⟩
  intro j hj
  change j ∈ active ↔ _
  exact (Finset.mem_filter.trans ⟨fun hk => (hA ⟨j,hj⟩).1.mpr hk.2,
    fun hk => ⟨mem_range.mpr hj,(hA ⟨j,hj⟩).1.mp hk⟩⟩)

end SBM.RegularizedFiniteReplayHistory
