import SBM.SelectedProposalScreenLaw
import SBM.RegularizedProposalPolicy

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionPacking SBM.SelectionSampler SBM.SelectionProtocolGrid

namespace SBM

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
variable {P : Measure Ω} {F : StochasticBasis Ω P}

/-- Acceptance is a subset of successful sampling. Under the independent
row and uniform law, the selected incoming field satisfies the soft screen. -/
theorem SelectionSampler.ProposalParameters.regularizedCandidate_screen
    (p : ProposalParameters) (place : ℕ → ℕ) (hPlace : Monotone place)
    (β K : ℝ) (n i : ℕ) (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    {a : Ω → S} (ha : Measurable a) {Q : Measure S} [SigmaFinite Q]
    (v : S → ℝ → ℝ) (hv : Measurable (Function.uncurry v))
    (hrow : ∀ ω, regularizedProposalRow p.mesh u (place i) ω = v (a ω))
    (hLaw : HasLaw (fun ω => (a ω, uniform i ω)) (Q.prod standardUniform) P) :
    let q := p.regularizedCandidate place hPlace β K n u hu uniform hUniform i
    ∀ᵐ ω ∂P, ω ∈ q.selected →
      0 < rowScreen p.depth p.mesh p.gaussianWeight p.lowerScreen p.upperScreen
        (regularizedProposalRow p.mesh u (place i) ω) (q.center ω) := by
  intro q
  classical
  have h := (hLaw.measurePreserving (ha.prodMk ((hUniform i).mono
    (F.filtration.le 0) le_rfl))).quasiMeasurePreserving.ae (p.rowScreen_ae_pos_of_product v hv Q)
  filter_upwards [h] with ω hω
  intro hAccept
  let C (j : ℕ) (ω' : Ω) := p.rowCDF (regularizedProposalRow p.mesh u (place j) ω')
  let A (j : ℕ) : Set Ω := {ω' | (ω', uniform j ω') ∈ inverseDomain (C j)}
  let X (j : ℕ) (ω' : Ω) := generalizedInverse (C j) (ω', uniform j ω')
  change i ∈ gridAccepted A X n p.mesh β K ω at hAccept
  have hMem : i ∈ gridProposals A n ω := mem_proposals_of_mem_accepted hAccept
  have hSuccess : (ω, uniform i ω) ∈ inverseDomain (C i) := by
    have hh : ω ∈ A i := (Finset.mem_filter.mp hMem).2
    exact hh
  have hD : (a ω, uniform i ω) ∈ inverseDomain (fun a' => p.rowCDF (v a')) := by
    simpa only [inverseDomain, mem_setOf_eq, C, hrow] using hSuccess
  change 0 < rowScreen _ _ _ _ _ (regularizedProposalRow p.mesh u (place i) ω) (X i ω)
  rw [hrow]
  have hX : X i ω = generalizedInverse (fun a' => p.rowCDF (v a')) (a ω, uniform i ω) := by
    simp only [X, generalizedInverse, inverseDomain, mem_setOf_eq, C, hrow]
  rw [hX]
  exact hω hD

end SBM
