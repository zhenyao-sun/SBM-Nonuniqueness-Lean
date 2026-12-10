import SBM.RegularizedReplayPairLaw
import SBM.ReplayRectangleObservation

open Filter MeasureTheory Set
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionSampler

namespace SBM

/-- A finite-grid estimate can use the exact chronological history and
its reference sign likelihood, while its conclusion concerns the
actual paired fields on their canonical auxiliary space. -/
noncomputable def CanonicalReplayRectangleLower
    {η D : ℝ} (hη : 0 < η) (N : ℕ) (p : ProposalParameters) (β K : ℝ)
    (w : ℝ → ℝ) (hwm : Measurable w) (hunit : (∫ y, w y ^ 2) = 1) (lower : ℝ) : Prop :=
  let n := tentGridSize N
  let schedule := RegularizedProposalSchedule.dyadic N
  let slots := schedule.slot n
  let ν := uniformGrid n
  let F₀ := gaussianNoiseBasis.withAuxiliary ν
  let W₀ := canonicalWhiteNoise.withAuxiliary ν
  let F₁ := F₀.withAuxiliary (replayPairSeedLaw slots)
  let W₁ := W₀.withAuxiliary (replayPairSeedLaw slots)
  let P := auxiliaryMeasure gaussianNoiseMeasure ν
  let Ω := AuxiliarySample gaussianNoiseMeasure ν
  let u := canonicalRegularizedTent hη ∘ (auxiliaryFst : Ω → _)
  ∀ hu : Measurable[F₀.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2),
  let uniform (j : ℕ) := gridUniformAt (n := n) j ∘ (auxiliarySnd : Ω → GridUniforms n)
  let hUniform (j : ℕ) := (measurable_gridUniformAt (n := n) j).comp
    (gaussianNoiseBasis.measurable_auxiliary_seed (ν := ν))
  let q (j : ℕ) := p.regularizedProposal schedule β K n u hu uniform hUniform j
  let d := BoundedPredictableField.tentHeat F₀
  let policy (j : ℕ) (V : RegularizedReplayState W₀ η d) :=
    p.regularizedProposal schedule β K n V.field V.field_predictable uniform hUniform j
  ∀ (U : Signs slots → RegularizedReplayState W₀ η d)
    (H : RegularizedFiniteReplayHistory W₀ η p.mesh D 1 p.mesh_pos d w slots hwm hunit policy U)
    (L R : RegularizedReplayState W₁ η (BoundedPredictableField.tentHeat F₁)),
    RegularizedCanonicalSlotAlignment W₀ P η p.mesh D u w slots
      (fun j => (q j).selected) (fun j => (q j).center)
      (fun e j => (policy j (H.state e j)).selected) (fun e j => (policy j (H.state e j)).center)
      (fun e => (U e).field) (fun e => (U e).control) →
    (∀ z t x, 0 < t → L.field z t x = (U (auxiliarySnd z).1).field (auxiliaryFst z) t x) →
    (∀ z t x, 0 < t → R.field z t x = (U (auxiliarySnd z).2).field (auxiliaryFst z) t x) →
    lower ≤ replayRectangleDistance (auxiliaryMeasure P (replayPairSeedLaw slots)) L.field R.field

theorem canonicalReplayRectangleLower_zero
    {η D : ℝ} (hη : 0 < η) (N : ℕ) (p : ProposalParameters) (β K : ℝ)
    (w : ℝ → ℝ) (hwm : Measurable w) (hunit : (∫ y, w y ^ 2) = 1) :
    CanonicalReplayRectangleLower (D := D) hη N p β K w hwm hunit 0 := by
  unfold CanonicalReplayRectangleLower
  intro n schedule slots ν F₀ W₀ F₁ W₁ P Ω u hu uniform hUniform q d policy U H L R _ _ _
  exact replayRectangleDistance_nonneg _ _ _

end SBM
