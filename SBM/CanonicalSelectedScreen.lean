import SBM.RegularizedCandidateScreen
import SBM.CanonicalReplaySelectionFrequency

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionPacking SBM.SelectionSampler SBM.SelectionSourceBudget

namespace SBM

/-- On the completed canonical reference space, the actual selected
center passes the archived soft screen on the actual incoming field. -/
theorem canonical_regularized_selected_screen {η : ℝ} (hη : 0 < η)
    (N : ℕ) (p : ProposalParameters) (β K : ℝ) (i : Fin (tentGridSize N)) :
    let n := tentGridSize N
    let ν := uniformGrid n
    let F := gaussianNoiseBasis.withAuxiliary ν
    let schedule := RegularizedProposalSchedule.dyadic N
    let Ω := AuxiliarySample gaussianNoiseMeasure ν
    let u := canonicalRegularizedTent hη ∘ (auxiliaryFst : Ω → _)
    ∃ hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2),
    let uniform (j : ℕ) := gridUniformAt (n := n) j ∘ (auxiliarySnd : Ω → GridUniforms n)
    let hUniform (j : ℕ) := (measurable_gridUniformAt (n := n) j).comp
      (gaussianNoiseBasis.measurable_auxiliary_seed (ν := ν))
    let q := p.regularizedProposal schedule β K n u hu uniform hUniform (schedule.slot i)
    ∀ᵐ ω ∂auxiliaryMeasure gaussianNoiseMeasure ν, ω ∈ q.selected →
      0 < rowScreen p.depth p.mesh p.gaussianWeight p.lowerScreen p.upperScreen
        (u ω (sourceGridClock p.mesh (schedule.slot i))) (q.center ω) := by
  intro n ν F schedule Ω u
  obtain ⟨hu₀, ht, hm, hMild, _⟩ := canonicalRegularizedTent_spec hη
  obtain ⟨hu, _, _, _⟩ := canonicalWhiteNoise.regularized_tent_withAuxiliary (ν := ν)
    (canonicalRegularizedTent hη) hu₀ ht hm hMild
  refine ⟨hu, ?_⟩
  intro uniform hUniform q
  let P := auxiliaryMeasure gaussianNoiseMeasure ν
  let j := schedule.slot i
  let v := regularizedProposalRow p.mesh (canonicalRegularizedTent hη) j
  have hv : Measurable (Function.uncurry v) :=
    (gaussianNoiseBasis.measurable_regularizedProposalRow p.mesh_pos.le
      (canonicalRegularizedTent hη) hu₀ j).mono
      (sup_le_sup (MeasurableSpace.comap_mono (gaussianNoiseBasis.filtration.le _)) le_rfl) le_rfl
  have ha : Measurable (auxiliaryFst : Ω → GaussianNoiseSample) := measurePreserving_auxiliary_fst.measurable
  have hSeed : HasLaw (fun ω : Ω => (auxiliaryFst ω, auxiliarySnd ω))
      (gaussianNoiseMeasure.prod ν) P :=
    ⟨(ha.prodMk measurePreserving_auxiliary_snd.measurable).aemeasurable, auxiliary_joint_law⟩
  have hEval : Measurable (fun z : GridUniforms n => z i) := measurable_pi_apply i
  have hCoord : HasLaw (fun z : GaussianNoiseSample × GridUniforms n => (z.1, z.2 i))
      (gaussianNoiseMeasure.prod standardUniform) (gaussianNoiseMeasure.prod ν) := by
    refine ⟨(measurable_fst.prodMk (hEval.comp measurable_snd)).aemeasurable, ?_⟩
    change (gaussianNoiseMeasure.prod ν).map (Prod.map id (fun a => a i)) = _
    rw [← Measure.map_prod_map _ _ measurable_id hEval, Measure.map_id,
      uniform_coordinate n i]
  have hLaw : HasLaw (fun ω : Ω => (auxiliaryFst ω, uniform i ω))
      (gaussianNoiseMeasure.prod standardUniform) P := by
    have hi : i.val < n := i.isLt
    have he : (fun ω : Ω => (auxiliaryFst ω, uniform i ω)) =
        (fun ω : Ω => (auxiliaryFst ω, auxiliarySnd ω i)) := by
      ext ω
      · rfl
      · simp only [uniform, Function.comp_apply, gridUniformAt, dif_pos hi]
        exact congrArg (auxiliarySnd ω) (Fin.ext rfl)
    rw [he]
    exact hCoord.fun_comp hSeed
  have hS := p.regularizedCandidate_screen schedule.slot schedule.strictMono_slot.monotone
    β K n i u hu uniform hUniform ha v hv (fun ω => rfl) hLaw
  have hCandidate := p.regularizedProposal_at_candidate schedule β K n i i.isLt u hu uniform hUniform
  have hj : schedule.slot (i : ℕ) ≠ 0 := by
    change 2 ^ N + 4 * i.val ≠ 0
    positivity
  dsimp only [q]
  rw [hCandidate]
  filter_upwards [hS] with ω hω
  intro hSelected
  have hRow : regularizedProposalRow p.mesh u (schedule.slot (i : ℕ)) ω =
      u ω (sourceGridClock p.mesh (schedule.slot i)) := by
    unfold regularizedProposalRow
    funext x
    rw [if_neg hj]
  rw [← hRow]
  exact hω hSelected

end SBM
