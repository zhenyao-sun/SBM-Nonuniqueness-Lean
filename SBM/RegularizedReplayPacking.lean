import SBM.RegularizedReplaySlotSupport

open MeasureTheory Filter Set Finset
open SBM.SelectionPacking SBM.SelectionSampler SBM.SelectionProtocolGrid

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

/-- The policy read on one terminal field obeys the exact finite
greedy packing constraint, using its actual selected centers. -/
theorem SelectionSampler.ProposalParameters.terminal_selected_packing
    (p : ProposalParameters) (schedule : RegularizedProposalSchedule) (β K : ℝ) (n : ℕ)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (ω : Ω) :
    let q (j : ℕ) := p.regularizedProposal schedule β K n u hu uniform hUniform (schedule.slot j)
    let active : Finset ℕ := by classical exact (range n).filter (fun j => ω ∈ (q j).selected)
    let x (j : ℕ) := (q j).center ω
    ∀ i ∈ active, (∑ j ∈ active.filter (· < i), p.mesh * gridDistance p.mesh x i j ^ (-β)) ≤ K := by
  classical
  intro q active x
  let C (j : ℕ) (a : Ω) := p.rowCDF (regularizedProposalRow p.mesh u (schedule.slot j) a)
  let A (j : ℕ) : Set Ω := {a | (a, uniform j a) ∈ inverseDomain (C j)}
  let X (j : ℕ) (a : Ω) := generalizedInverse (C j) (a, uniform j a)
  have hSel (j : ℕ) (hj : j < n) : ω ∈ (q j).selected ↔
      j ∈ gridAccepted A X n p.mesh β K ω := by
    dsimp [q]
    rw [p.regularizedProposal_at_candidate schedule β K n j hj u hu uniform hUniform]
    rfl
  have hX (j : ℕ) (hj : j < n) : x j = X j ω := by
    dsimp [x,q]
    rw [p.regularizedProposal_at_candidate schedule β K n j hj u hu uniform hUniform]
    rfl
  have he : active = gridAccepted A X n p.mesh β K ω := by
    ext j
    constructor
    · intro hj
      have h := Finset.mem_filter.mp hj
      exact (hSel j (mem_range.mp h.1)).mp h.2
    · intro hj
      exact Finset.mem_filter.mpr ⟨mem_range.mpr (lt_of_mem_accepted hj),
        (hSel j (lt_of_mem_accepted hj)).mpr hj⟩
  intro i hi
  have hi' : i ∈ gridAccepted A X n p.mesh β K ω := he ▸ hi
  have hBound := gridAccepted_costs A X n p.mesh β K ω i hi'
  have hGrid (j : ℕ) (hj : j ∈ active.filter (· < i)) :
      gridDistance p.mesh x i j = gridDistance p.mesh (fun i => X i ω) i j := by
    unfold gridDistance
    rw [hX i (lt_of_mem_accepted hi'), hX j (mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1)]
  rw [Finset.sum_congr rfl (fun j hj => congrArg (fun r => p.mesh * r ^ (-β)) (hGrid j hj)), he]
  exact hBound

end SBM
