import SBM.RegularizedProposalPolicy
import SBM.RegularizedReplayPullback
import SBM.RandomBumpCongruence

open MeasureTheory Filter Set Function
open scoped Classical NNReal
open SBM.SelectionSampler SBM.SelectionSignProjection SBM.SelectionSourceBudget SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
variable {F : StochasticBasis Ω P} {F' : StochasticBasis Ξ Q}

set_option maxHeartbeats 700000 in
/-- A chronological slot and its controls commute with a filtered
realization of the noise and the seed. The screened proposal is
recomputed on the realized field and therefore uses the same center. -/
theorem RegularizedReplayState.exists_policySlot_pullback
    {W : WhiteNoise F} {W' : WhiteNoise F'} {η D : ℝ}
    {d : BoundedPredictableField F} {d' : BoundedPredictableField F'}
    (U V : RegularizedReplayState W η d) {ψ : Ξ → Ω} (hψ : MeasurePreserving ψ Q P)
    (hF : ∀ t ≥ 0, Measurable[F'.filtration t, F.filtration t] ψ)
    (hW : ∀ r, W'.value r =ᵐ[Q] W.value r ∘ ψ) (hd : d'.val = d.val ∘ ψ)
    (p : ProposalParameters) (schedule : RegularizedProposalSchedule) (β K : ℝ) (n i : ℕ) (e : Bool)
    (uniform : ℕ → Ω → ℝ) (hUniform : ∀ j, Measurable[F.filtration 0] (uniform j))
    {w : ℝ → ℝ} (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1)
    (hs : 0 ≤ sourceGridClock p.mesh i)
    (hslot : let s := sourceGridClock p.mesh i
      let q := p.regularizedProposal schedule β K n U.field U.field_predictable uniform hUniform i
      let a := signValue e * tilt D / Real.sqrt p.mesh
      ∃ B : ℝ → Ω → ℝ, (∀ ω, Continuous (fun t => B t ω)) ∧
        (∀ t, B t =ᵐ[P] W.walshProcess
          (PredictableL2.ofStartMeasurableBump hs (le_add_of_nonneg_right p.mesh_pos.le) p.mesh_pos
            q.center_measurable hw hunit) t) ∧
        ∃ Z : RegularizedSelectedReplaySlot W η s p.mesh D a d U.control q.selected
          (fun ω => sourceBump p.mesh (q.center ω) w) B,
          Z.field = V.field ∧
            ∀ ω t y, V.control ω t y = U.control ω t y +
              selectedReplayControl q.selected s p.mesh a (fun ω => sourceBump p.mesh (q.center ω) w)
                Z.coordinate Z.stopping ω t y) :
    let s := sourceGridClock p.mesh i
    let U' := U.pullback hψ hF hW hd
    let V' := V.pullback hψ hF hW hd
    let q := p.regularizedProposal schedule β K n U'.field U'.field_predictable
      (fun j => uniform j ∘ ψ) (fun j => (hUniform j).comp (hF 0 le_rfl)) i
    let a := signValue e * tilt D / Real.sqrt p.mesh
    ∃ B : ℝ → Ξ → ℝ, (∀ ξ, Continuous (fun t => B t ξ)) ∧
      (∀ t, B t =ᵐ[Q] W'.walshProcess
        (PredictableL2.ofStartMeasurableBump hs (le_add_of_nonneg_right p.mesh_pos.le) p.mesh_pos
          q.center_measurable hw hunit) t) ∧
      ∃ Z : RegularizedSelectedReplaySlot W' η s p.mesh D a d' U'.control q.selected
        (fun ξ => sourceBump p.mesh (q.center ξ) w) B,
        Z.field = V'.field ∧
          ∀ ξ t y, V'.control ξ t y = U'.control ξ t y +
            selectedReplayControl q.selected s p.mesh a (fun ξ => sourceBump p.mesh (q.center ξ) w)
              Z.coordinate Z.stopping ξ t y := by
  intro s U' V' q a
  let q₀ := p.regularizedProposal schedule β K n U.field U.field_predictable uniform hUniform i
  obtain ⟨hA, hX⟩ := p.regularizedProposal_comp schedule β K n i ψ U.field U.field_predictable U'.field_predictable
    uniform hUniform (fun j => (hUniform j).comp (hF 0 le_rfl))
  change q.selected = ψ ⁻¹' q₀.selected at hA
  change q.center = q₀.center ∘ ψ at hX
  obtain ⟨B, hBc, hBe, Z, hZ, hctrl⟩ := hslot
  let B' (t : ℝ) := B t ∘ ψ
  let Z' := Z.pullback hs hψ hF hW hd
  have hB (t : ℝ) : B' t =ᵐ[Q] W'.walshProcess
      (PredictableL2.ofStartMeasurableBump hs (le_add_of_nonneg_right p.mesh_pos.le) p.mesh_pos
        q.center_measurable hw hunit) t := by
    have hpull := W.walshProcess_startMeasurableBump_pullback W' hψ hF hW hs
      (le_add_of_nonneg_right p.mesh_pos.le) p.mesh_pos q₀.center_measurable hw hunit t
    have hcenter : ∀ᵐ ξ ∂Q, (q₀.center ∘ ψ) ξ = q.center ξ := ae_of_all _ fun ξ => congr_fun hX.symm ξ
    have hcong := W'.walshProcess_startMeasurableBump_congr hs
      (le_add_of_nonneg_right p.mesh_pos.le) p.mesh_pos (q₀.center_measurable.comp (hF s hs))
      q.center_measurable hcenter hw hunit t
    exact ((hBe t).comp_tendsto hψ.quasiMeasurePreserving.tendsto_ae).trans (hpull.symm.trans hcong)
  refine ⟨B', fun ξ => hBc (ψ ξ), hB, ?_⟩
  have hBump : (fun ξ => sourceBump p.mesh (q.center ξ) w) =
      (fun ω => sourceBump p.mesh (q₀.center ω) w) ∘ ψ := by rw [hX]; rfl
  rw [hA, hBump]
  refine ⟨Z', congrArg (fun f : Field Ω => f ∘ ψ) hZ, ?_⟩
  intro ξ t y
  exact hctrl (ψ ξ) t y

end SBM
