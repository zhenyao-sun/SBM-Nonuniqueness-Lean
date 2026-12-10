import SBM.CanonicalSelectedPolicyScreens
import SBM.CanonicalSelectedMassLower

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSampler SBM.SelectionSignProjection SBM.SelectionSignLaw
open SBM.SelectionSignedSourceMass SBM.SelectionScreenedVariance

namespace SBM

/-- The upper heat constant from the finest incoming Gaussian screen. -/
noncomputable def selectedHeatConstant (p : ProposalParameters) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (8 * p.gaussianWeight) * p.upperScreen

/-- The lower heat constant on the inner occupation rectangle. -/
noncomputable def selectedHeatLower (p : ProposalParameters) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-4) * p.lowerScreen

/-- The normalized occupation mean lower bound. -/
noncomputable def selectedOccupationLower (p : ProposalParameters) (w : ℝ → ℝ) : ℝ :=
  let A := selectedHeatConstant p
  let L := selectedHeatLower p
  let K := 8 * A ^ 2 + 8 * kernelConstant * A
  (Real.sqrt (L / 2) / 2 * ((L / 2) ^ 2 / K)) * ((1 / 2) * ∫ y in Icc (-1 : ℝ) 1, w y)

/-- The normalized occupation second moment bound. -/
noncomputable def selectedOccupationSecond (p : ProposalParameters) (w : ℝ → ℝ) : ℝ :=
  2 * selectedHeatConstant p * (∫ y, w y) ^ 2

theorem selectedOccupationLower_pos (p : ProposalParameters) (w : ℝ → ℝ)
    (hl : 0 < p.lowerScreen) (hC : 0 < p.upperScreen)
    (hw : Integrable w) (hw₀ : ∀ y, 0 ≤ w y)
    (hpos : ∀ y ∈ Icc (-1 : ℝ) 1, 0 < w y) :
    0 < selectedOccupationLower p w := by
  have hA : 0 < selectedHeatConstant p := by unfold selectedHeatConstant; positivity
  have hL : 0 < selectedHeatLower p := by unfold selectedHeatLower; positivity
  have hK : 0 < kernelConstant := by unfold kernelConstant; positivity
  have hI : 0 < ∫ y in Icc (-1 : ℝ) 1, w y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hw₀) hw.integrableOn).2
    rw [inter_eq_right.mpr (show Icc (-1 : ℝ) 1 ⊆ Function.support w from fun y hy => (hpos y hy).ne'),
      Real.volume_Icc]
    norm_num
  unfold selectedOccupationLower
  positivity

set_option maxHeartbeats 2600000 in
/-- The actual plus or minus replay on a selected canonical dyadic
slot has positive expected signed immigration, with a coefficient
uniform in the mesh and regularization. -/
theorem canonical_selected_forced_source_gain {Base : Type} [MeasurableSpace Base]
    {μ : Measure Base} [IsProbabilityMeasure μ] (G : StochasticBasis Base μ)
    {η D : ℝ} (hη : 0 < η) (hD : 0 < D) (N : ℕ) (p : ProposalParameters) (β K : ℝ)
    (hl : 0 < p.lowerScreen) (hC : 0 < p.upperScreen) (hb : p.gaussianWeight ≤ 1 / 8)
    {w : ℝ → ℝ} (hwi : Integrable w) (hwm : Measurable w) (hw₀ : ∀ y, 0 ≤ w y)
    (hSupp : ∀ y, 2 < |y| → w y = 0) {B : ℝ} (hB : 0 ≤ B) (hwB : ∀ y, |w y| ≤ B)
    (hunit : (∫ y, w y ^ 2) = 1)
    (hsmall : η / Real.sqrt p.mesh ≤ selectedHeatLower p / 8)
    (hLarge : 2 * (Real.sqrt (selectedOccupationSecond p w) *
      Real.sqrt (1 + selectedOccupationSecond p w)) ≤ selectedOccupationLower p w * D)
    {slots : ℕ} {select : Signs slots → Fin slots → Set Base}
    {center : Signs slots → Fin slots → Base → ℝ} {field control : Signs slots → Field Base}
    (hField : ∀ e, Measurable[G.predictable] (fun z : Base × SpaceTime => field e z.1 z.2.1 z.2.2))
    (hControl : ∀ e, Measurable[G.predictable] (fun z : Base × SpaceTime => control e z.1 z.2.1 z.2.2))
    (i : Fin slots) (b : Bool) (hSelect : ∀ e, MeasurableSet (select e i)) :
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
    let s := sourceGridClock p.mesh i
    let gate := {z : Signs slots × Base | z.2 ∈ select (forceSign z.1 i b) i}
    (tilt D * (selectedOccupationLower p w / 2)) * p.mesh * P.real (q i).selected ≤
      signValue b * ∫ z in gate, (∫ r in s..s + p.mesh, ∫ x,
        regularizedDriftSource η (control (forceSign z.1 i b)) (field (forceSign z.1 i b)) z.2 r x)
          ∂(fairSigns slots).prod μ := by
  intro n ν F W P Ω u hu uniform hUniform q J hEP s gate
  obtain ⟨hs, hScr⟩ := canonical_selected_policy_screens hη N p β K hl hC i hu hEP
  have hA (j : ℕ) : MeasurableSet[F.filtration (sourceGridClock p.mesh j)] (q j).selected :=
    (q j).selected_measurable
  have hX (j : ℕ) : Measurable[F.filtration (sourceGridClock p.mesh j)] (q j).center :=
    (q j).center_measurable
  have hSupp' (y : ℝ) (hy : y ∉ Icc (-2 : ℝ) 2) : w y = 0 :=
    hSupp y (lt_of_not_ge (fun h => hy (abs_le.mp h)))
  obtain ⟨hOcc, hMean, hSq⟩ := J.selected_occupation_of_canonical_screens hη p.mesh_pos i hs
    (hA i) hEP (hX i) (q i).center_bound hwi hwm hw₀ hSupp'
    p.gaussianWeight_pos.le hb hl hC (hScr.mono fun _ h => ⟨h.1,h.2.1⟩) hsmall
  obtain ⟨hu₀, hzero, hMom, hMild, _⟩ := canonicalRegularizedTent_spec hη
  obtain ⟨_, _, hMom', _⟩ := canonicalWhiteNoise.regularized_tent_withAuxiliary (ν := ν)
    (canonicalRegularizedTent hη) hu₀ hzero hMom hMild
  obtain ⟨M, _, hM⟩ := hMom' (s + p.mesh)
  obtain ⟨hRate, hRate'⟩ := J.selected_reference_rates_integrable hη.le p.mesh_pos i b
    (hA i) (hX i) zero_le_one (by norm_num : (0 : ℝ) ≤ 2) hB (q i).center_bound hwm hSupp hwB hunit hu hM
  exact J.forced_signed_source_mass_lower p.mesh_pos hD i b hSelect hA hEP hX
    hwm hw₀ hunit hu hField hControl hRate hRate' hOcc hMean hSq hLarge

end SBM
