import SBM.CanonicalSelectedPolicyScreens
import SBM.CanonicalSelectedUnforcedPrefix
import SBM.CanonicalForcedPrefixMoment

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSampler SBM.SelectionPacking SBM.SelectionInitialScreens
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

set_option maxHeartbeats 2600000 in
/-- The actual terminal replay with either current sign forced
inherits the canonical terminal Gaussian screen at the freeze. -/
theorem canonical_selected_forced_prefix_bound {Base : Type} [MeasurableSpace Base]
    {μ : Measure Base} [IsProbabilityMeasure μ] (G : StochasticBasis Base μ)
    {η D : ℝ} (hη : 0 < η) (N : ℕ) (p : ProposalParameters) (β K : ℝ)
    (hMesh : p.mesh = dyadicRadius N) (hDepth : N ≤ p.depth)
    (hl : 0 < p.lowerScreen) (hC : 0 < p.upperScreen)
    {α : ℝ} (hα : 0 < α) (hcmp : (2 * p.gaussianWeight) * (1 + 2 * α) ≤ α)
    {w : ℝ → ℝ} {slots : ℕ} {select : Signs slots → Fin slots → Set Base}
    {center : Signs slots → Fin slots → Base → ℝ} {field control : Signs slots → Field Base}
    (hField : ∀ e, Measurable[G.predictable] (fun z : Base × SpaceTime => field e z.1 z.2.1 z.2.2))
    (i : Fin slots) (b : Bool) (hSelect : ∀ e, MeasurableSet (select e i))
    (hCenter : ∀ e, Measurable (center e i)) :
    let n := tentGridSize N
    let ν := uniformGrid n
    let F := gaussianNoiseBasis.withAuxiliary ν
    let W := canonicalWhiteNoise.withAuxiliary ν
    let P := auxiliaryMeasure gaussianNoiseMeasure ν
    let Ω := AuxiliarySample gaussianNoiseMeasure ν
    let u := canonicalRegularizedTent hη ∘ (auxiliaryFst : Ω → _)
    ∀ hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2),
    let uniform (j : ℕ) := gridUniformAt (n := n) j ∘ (auxiliarySnd : Ω → GridUniforms n)
    let hUniform (j : ℕ) := (measurable_gridUniformAt (n := n) j).comp
      (gaussianNoiseBasis.measurable_auxiliary_seed (ν := ν))
    let q (j : ℕ) := p.regularizedProposal (RegularizedProposalSchedule.dyadic N) β K n u hu uniform hUniform j
    RegularizedCanonicalSlotAlignment W μ η p.mesh D u w slots
      (fun j => (q j).selected) (fun j => (q j).center) select center field control →
    P (q i).selected ≠ 0 →
    let t := sourceGridClock p.mesh (i.val + 1)
    let Q := (fairSigns slots).prod μ
    let gate := {z : Signs slots × Base | z.2 ∈ select (forceSign z.1 i b) i}
    let Y (z : Signs slots × Base) := prefixScreen N
      (fun j => fieldDyadicScreen (2*α) (center (forceSign z.1 i b) i z.2) j (field (forceSign z.1 i b) z.2 t))
    let C' := Real.exp (2 * p.gaussianWeight) * p.upperScreen
    Q gate = P (q i).selected ∧ Integrable Y Q[|gate] ∧
      (∫ z, Y z ∂Q[|gate]) ≤ (3 / 2) * (Real.exp (2 * α) *
        (C' + Real.sqrt C' / (1 - (Real.sqrt 2)⁻¹))) := by
  intro n ν F W P Ω u hu uniform hUniform q J hEP t Q gate Y C'
  obtain ⟨hs, hScr⟩ := canonical_selected_policy_screens hη N p β K hl hC i hu hEP
  let s := sourceGridClock p.mesh i
  have htRel : t = s + dyadicRadius N := by
    change sourceGridClock p.mesh i + p.mesh = _
    rw [← hMesh]
  have ht : 0 < t := htRel ▸ add_pos_of_pos_of_nonneg hs
    (Real.rpow_nonneg (by norm_num) _)
  have hA := (q i).selected_measurable
  have hX := (q i).center_measurable
  have V := canonical_selected_unforced_prefix hη hs N hA hEP hX
    (q i).center_bound hα p.gaussianWeight_pos hcmp hC.le
    (hScr.mono fun _ h k hk => h.2.2 k (hk.trans hDepth))
  have hU : Measurable (fun z : Ω × ℝ => u z.1 t z.2) :=
    (hu.mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hF (e : Signs slots) : Measurable (fun z : Base × ℝ => field e z.1 t z.2) :=
    ((hField e).mono G.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  rw [← htRel] at V
  obtain ⟨he, hI, hBound⟩ := J.forced_selected_prefix_moment i b N (2*α) ht
    hSelect hA hEP hCenter (hX.mono (F.filtration.le s) le_rfl) hU hF V.1 V.2.2
  exact ⟨he,hI,hBound.trans (mul_le_mul_of_nonneg_left V.2.1 (by norm_num))⟩

end SBM
