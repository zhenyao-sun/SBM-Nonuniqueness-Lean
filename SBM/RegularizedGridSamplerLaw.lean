import SBM.RegularizedProposalPolicy
import SBM.TemperedGridProfiles
import SBM.SelectionProtocolGrid

open MeasureTheory Set Filter
open SBM.SelectionLimit SBM.SelectionPacking SBM.SelectionSampler SBM.SelectionProtocolGrid

namespace SBM

private theorem rowCDF_eq_of_positivePart (p : ProposalParameters) {v : ℝ → ℝ}
    {f : WeightedProfile} (h : ∀ᵐ x, max (v x) 0 = fieldValue f x) :
    p.rowCDF v = proposalCDF
      (screenedKernel p.depth p.mesh_pos p.gaussianWeight_pos p.strength_pos
        p.lowerScreen p.upperScreen p.exponent) f := by
  have hMax : p.rowCDF v = p.rowCDF (fun x => max (v x) 0) := by
    funext t
    unfold ProposalParameters.rowCDF ProposalParameters.rowDensity rowProposalDensity
      rowBaseDensity rowScreen rowLocalMass rowGaussianAverage
    simp only [max_eq_left (le_max_right _ _)]
  exact hMax.trans ((p.rowCDF_congr_ae h).trans (funext (p.rowCDF_eq_profile f)))

/-- The actual chronological sampler and the finite-grid sampler agree
at a candidate slot whenever their fixed rows and uniforms agree. It
suffices to identify the spatial rows almost everywhere. -/
theorem SelectionSampler.ProposalParameters.regularizedCandidate_ae_gridSelection
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}
    (p : ProposalParameters) (place : ℕ → ℕ) (hPlace : Monotone place)
    (β K : ℝ) {n : ℕ} (i : Fin n) (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    (Z : Ω → FieldGrid n × GridUniforms n)
    (hZ : ∀ᵐ ω ∂P, ∀ j : Fin n,
      (∀ᵐ x, max (regularizedProposalRow p.mesh u (place j) ω x) 0 =
        fieldValue ((Z ω).1 j) x) ∧ uniform j ω = (Z ω).2 j) :
    let G := screenedKernel p.depth p.mesh_pos p.gaussianWeight_pos p.strength_pos
      p.lowerScreen p.upperScreen p.exponent
    (∀ᵐ ω ∂P,
      (ω ∈ (p.regularizedCandidate place hPlace β K n u hu uniform hUniform i).selected ↔
        Z ω ∈ sampledSelection G p.mesh β K i) ∧
      (p.regularizedCandidate place hPlace β K n u hu uniform hUniform i).center ω =
        gridCenter G i (Z ω)) := by
  classical
  let G := screenedKernel p.depth p.mesh_pos p.gaussianWeight_pos p.strength_pos
    p.lowerScreen p.upperScreen p.exponent
  change ∀ᵐ ω ∂P, _
  filter_upwards [hZ] with ω hω
  let C (j : ℕ) (a : Ω) := p.rowCDF (regularizedProposalRow p.mesh u (place j) a)
  let A (j : ℕ) : Set Ω := {a | (a, uniform j a) ∈ inverseDomain (C j)}
  let X (j : ℕ) (a : Ω) := generalizedInverse (C j) (a, uniform j a)
  have hC (j : Fin n) : C j ω = proposalCDF G ((Z ω).1 j) :=
    rowCDF_eq_of_positivePart p (hω j).1
  have hA (j : Fin n) : ω ∈ A j ↔ Z ω ∈ sampledProposal G n j := by
    simp only [A, inverseDomain, mem_setOf_eq, sampledProposal, dif_pos j.isLt, gridPresent,
      proposalUniforms, mem_Ioc, (hω j).2, hC j]
  have hX (j : Fin n) : X j ω = sampledLocation G n j (Z ω) := by
    rw [sampledLocation, dif_pos j.isLt]
    unfold X gridCenter generalizedInverse
    simp only [inverseDomain, mem_setOf_eq, (hω j).2, hC j]
  constructor
  · change i.val ∈ gridAccepted A X n p.mesh β K ω ↔
      i.val ∈ gridAccepted (sampledProposal G n) (sampledLocation G n) n p.mesh β K (Z ω)
    let B (j : ℕ) := Z ⁻¹' sampledProposal G n j
    let Y (j : ℕ) := sampledLocation G n j ∘ Z
    change i.val ∈ gridAccepted A X n p.mesh β K ω ↔ i.val ∈ gridAccepted B Y n p.mesh β K ω
    exact gridAccepted_mem_of_prefix i.isLt p.mesh β K ω
      (fun j hj => hA ⟨j, hj.trans_lt i.isLt⟩) (fun j hj => hX ⟨j, hj.trans_lt i.isLt⟩)
  · change X i ω = gridCenter G i (Z ω)
    exact (hX i).trans (dif_pos i.isLt)

end SBM
