import SBM.CanonicalSelectedOccupation
import SBM.SelectionScreenInitialEnvelope

open MeasureTheory ProbabilityTheory Set Filter Finset
open SBM.SelectionSampler SBM.SelectionPacking SBM.SelectionScreenInitialEnvelope

namespace SBM

set_option maxHeartbeats 1800000 in
/-- Every active canonical reference slot has the actual incoming
mass, finest Gaussian and dyadic-prefix screens. An inactive slot
has zero selection measure. -/
theorem canonical_selected_policy_screens {η : ℝ} (hη : 0 < η)
    (N : ℕ) (p : ProposalParameters) (β K : ℝ)
    (hl : 0 < p.lowerScreen) (hC : 0 < p.upperScreen) (i : ℕ) :
    let n := tentGridSize N
    let ν := uniformGrid n
    let F := gaussianNoiseBasis.withAuxiliary ν
    let schedule := RegularizedProposalSchedule.dyadic N
    let Ω := AuxiliarySample gaussianNoiseMeasure ν
    let u := canonicalRegularizedTent hη ∘ (auxiliaryFst : Ω → _)
    ∀ hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2),
    let uniform (j : ℕ) := gridUniformAt (n := n) j ∘ (auxiliarySnd : Ω → GridUniforms n)
    let hUniform (j : ℕ) := (measurable_gridUniformAt (n := n) j).comp
      (gaussianNoiseBasis.measurable_auxiliary_seed (ν := ν))
    let q := p.regularizedProposal schedule β K n u hu uniform hUniform i
    let s := sourceGridClock p.mesh i
    let P := auxiliaryMeasure gaussianNoiseMeasure ν
    P q.selected ≠ 0 →
    0 < s ∧ ∀ᵐ ω ∂P[|q.selected],
      p.lowerScreen * p.mesh ≤ rowLocalMass p.mesh (u ω s) (q.center ω) ∧
      rowGaussianAverage p.gaussianWeight p.mesh (u ω s) (q.center ω) ≤ p.upperScreen ∧
      ∀ k ≤ p.depth, (∑ j ∈ range (k+1), rowGaussianAverage p.gaussianWeight (dyadicRadius j)
        (u ω s) (q.center ω)) ≤ p.upperScreen * ((k : ℝ) + 1) := by
  intro n ν F schedule Ω u hu uniform hUniform q s P hP
  have hSlot : ∃ j < n, schedule.slot j = i := by
    by_contra hn
    apply hP
    have hEmpty : q.selected = ∅ := by
      change (p.regularizedProposal schedule β K n u hu uniform hUniform i).selected = ∅
      unfold ProposalParameters.regularizedProposal
      rw [dif_neg hn]
    rw [hEmpty, measure_empty]
  obtain ⟨j, hj, hji⟩ := hSlot
  let j' : Fin n := ⟨j, hj⟩
  have hSlot' : schedule.slot j' = i := hji
  have hi : 0 < i := by
    rw [← hji]
    change 0 < 2 ^ N + 4 * j
    positivity
  have hs : 0 < s := by
    dsimp [s]
    rw [sourceGridClock_eq_mul]
    exact mul_pos (by exact_mod_cast hi) p.mesh_pos
  obtain ⟨hu', hScreen⟩ := canonical_regularized_selected_screen hη N p β K j'
  have hS : ∀ᵐ ω ∂P, ω ∈ q.selected →
      0 < rowScreen p.depth p.mesh p.gaussianWeight p.lowerScreen p.upperScreen (u ω s) (q.center ω) := by
    change ∀ᵐ ω ∂P, ω ∈
      (p.regularizedProposal schedule β K n u hu uniform hUniform (schedule.slot (j' : ℕ))).selected →
      0 < rowScreen p.depth p.mesh p.gaussianWeight p.lowerScreen p.upperScreen
        (u ω (sourceGridClock p.mesh (schedule.slot (j' : ℕ))))
        ((p.regularizedProposal schedule β K n u hu uniform hUniform (schedule.slot (j' : ℕ))).center ω)
      at hScreen
    rw [hSlot'] at hScreen
    exact hScreen
  refine ⟨hs, Measure.smul_absolutelyContinuous.ae_le ?_⟩
  filter_upwards [ae_restrict_of_ae hS, ae_restrict_mem (F.filtration.le s _ q.selected_measurable)]
    with ω hw hω
  have hB := rowScreen_bounds_of_pos p.mesh_pos hl hC (hw hω)
  exact ⟨hB.1.le,hB.2.1.le,fun k hk => (hB.2.2 k hk).le⟩

end SBM
