import SBM.FrozenCanonicalInitialEvent
import SBM.RegularizedTerminalControlSupport
import SBM.CanonicalSelectedForcedGain
import SBM.CanonicalSelectedForcedPrefix

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSampler SBM.SelectionPacking SBM.SelectionInitialScreens SBM.SelectionInitialLocalization
open SBM.SelectionSignedSourceMass SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

/-- The frozen dyadic fields and their initial selection event at
one specified slot of the canonical replay. -/
noncomputable def CanonicalFrozenInitialSlot
    {η D : ℝ} (hη : 0 < η) (N : ℕ) (p : ProposalParameters) (β K α γ : ℝ)
    (w : ℝ → ℝ) (hwm : Measurable w) (hunit : (∫ y, w y ^ 2) = 1)
    {slots : ℕ} (i : Fin slots) (Horizon : ℝ) : Prop :=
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
    let d := BoundedPredictableField.tentHeat F
    let policy (j : ℕ) (V : RegularizedReplayState W η d) :=
      p.regularizedProposal (RegularizedProposalSchedule.dyadic N) β K n
        V.field V.field_predictable uniform hUniform j
    ∀ (U : Signs slots → RegularizedReplayState W η d)
      (H : RegularizedFiniteReplayHistory W η p.mesh D 1 p.mesh_pos d w slots hwm hunit policy U),
    RegularizedCanonicalSlotAlignment W P η p.mesh D u w slots
      (fun j => (q j).selected) (fun j => (q j).center)
      (fun e j => (policy j (H.state e j)).selected) (fun e j => (policy j (H.state e j)).center)
      (fun e => (U e).field) (fun e => (U e).control) →
    P (q i).selected ≠ 0 →
    let s := sourceGridClock p.mesh i
    let t := s+p.mesh
    let F' := F.withAuxiliary (fairSigns slots)
    let W' := W.withAuxiliary (fairSigns slots)
    let Q := auxiliaryMeasure P (fairSigns slots)
    let Ω' := AuxiliarySample P (fairSigns slots)
    let E := {z : Ω' | auxiliaryFst z ∈ (policy i (H.state (auxiliarySnd z) i)).selected}
    let X (z : Ω') := (policy i (H.state (auxiliarySnd z) i)).center (auxiliaryFst z)
    let c := tilt D * (selectedOccupationLower p w / 2)
    let C' := Real.exp (2*p.gaussianWeight) * p.upperScreen
    let B' := (3 / 2) * (Real.exp (2*α) * (C' + Real.sqrt C' / (1 - (Real.sqrt 2)⁻¹)))
    let cutoff := max (4 * (2 * Real.exp γ * localizationConstant γ + 1) / ((2*c/2)^2/12))
      (4 * (B' + 1) / ((2*c/2)^2/12))
    ∃ (VPlus VMinus : RegularizedReplayState W' η (BoundedPredictableField.tentHeat F')),
      (∀ z r x, 0 < r → 0 ≤ VPlus.field z r x ∧ 0 ≤ VMinus.field z r x) ∧
      (∀ z r x, r ∈ Icc s Horizon → VMinus.field z r x ≤ VPlus.field z r x) ∧
      (∀ z r x, t < r → VPlus.control z r x = 0 ∧ VMinus.control z r x = 0) ∧
      (∀ r > 0, ∀ x, ∀ᵐ z ∂Q,
        VPlus.field z r x = (H.state (forceSign (auxiliarySnd z) i true) (i.val+1)).field (auxiliaryFst z) r x ∧
        VMinus.field z r x = (H.state (forceSign (auxiliarySnd z) i false) (i.val+1)).field (auxiliaryFst z) r x) ∧
      (∀ z r x, 0 < r →
        VPlus.control z r x = (H.state (forceSign (auxiliarySnd z) i true) (i.val+1)).control (auxiliaryFst z) r x ∧
        VMinus.control z r x = (H.state (forceSign (auxiliarySnd z) i false) (i.val+1)).control (auxiliaryFst z) r x) ∧
      (∀ z x, VPlus.field z 0 x = tent x ∧ VMinus.field z 0 x = tent x) ∧
      let M (z : Ω') := ∫ x, VPlus.field z t x - VMinus.field z t x
      let T (z : Ω') := (∫ x, (VPlus.field z t x - VMinus.field z t x) *
        gapWeight (γ/2) (4*p.mesh) (X z) x) / p.mesh
      let Y (z : Ω') := prefixScreen N (fun j => fieldDyadicScreen (2*α) (X z) j (VMinus.field z t))
      let G := E ∩ {z | c*p.mesh ≤ M z ∧ M z ≤ cutoff*p.mesh ∧ T z ≤ cutoff ∧ Y z ≤ cutoff}
      MeasurableSet[F'.filtration t] G ∧ (((2*c)^2/96) * P.real (q i).selected ≤ Q.real G) ∧
        (∀ᵐ z ∂Q[|E], Integrable (fun x => (VPlus.field z t x - VMinus.field z t x) *
          gapWeight (γ/2) (4*p.mesh) (X z) x))

set_option maxHeartbeats 3800000 in
/-- A selected dyadic slot of the actual canonical replay has
opposite-sign frozen fields and the archived initial event with
uniform positive probability relative to selection. -/
theorem exists_canonical_actual_initial_slot
    {η D : ℝ} (hη : 0 < η) (hD : 0 < D) (N : ℕ)
    (p : ProposalParameters) (β K : ℝ)
    (hMesh : p.mesh = dyadicRadius N) (hDepth : N ≤ p.depth)
    (hl : 0 < p.lowerScreen) (hC : 0 < p.upperScreen) (hb : p.gaussianWeight ≤ 1 / 8)
    {α γ : ℝ} (hα : 0 < α) (hcmp : (2 * p.gaussianWeight) * (1 + 2 * α) ≤ α)
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 1 / 8)
    {w : ℝ → ℝ} (hwi : Integrable w) (hwm : Measurable w) (hw₀ : ∀ y, 0 ≤ w y)
    (hwpos : ∀ y ∈ Icc (-1 : ℝ) 1, 0 < w y)
    (hSupp : ∀ y, 2 < |y| → w y = 0)
    {B : ℝ} (hB : 0 ≤ B) (hwB : ∀ y, |w y| ≤ B)
    (hunit : (∫ y, w y ^ 2) = 1)
    (hsmall : η / Real.sqrt p.mesh ≤ selectedHeatLower p / 8)
    (hLarge : 2 * (Real.sqrt (selectedOccupationSecond p w) *
      Real.sqrt (1 + selectedOccupationSecond p w)) ≤ selectedOccupationLower p w * D)
    {slots : ℕ} (i : Fin slots) (Horizon : ℝ)
    (hHorizon : sourceGridClock p.mesh (i.val+1) ≤ Horizon) :
    CanonicalFrozenInitialSlot (D := D) hη N p β K α γ w hwm hunit i Horizon := by
  unfold CanonicalFrozenInitialSlot
  intro n ν F W P Ω u hu uniform hUniform q d policy U H J hEP s t F' W' Q Ω' E X c C' B' cutoff
  obtain ⟨hs, _⟩ := canonical_selected_policy_screens hη N p β K hl hC i hu hEP
  have ht : 0 < t := add_pos hs p.mesh_pos
  have hHan : t ≤ Horizon := hHorizon
  have hBf (x : ℝ) : |tent x| ≤ 1 := (abs_of_nonneg (tent_nonneg x)).trans_le (tent_le_one x)
  have hRef (r : ℝ) (hr : 0 < r) (x : ℝ) : ∀ᵐ ω ∂P, 0 ≤ u ω r x :=
    canonical_regularized_reference_nonnegative hη hr x
  have hMeas (e : Signs slots) (r x : ℝ) : Measurable (fun z => (U e).field z r x) :=
    ((U e).field_predictable.mono F.predictable_le le_rfl).comp
      (measurable_id.prodMk (measurable_const (a := (r,x))))
  have hTerminal := J.field_ae_nonnegative hRef hMeas
  obtain ⟨VMinus,VPlus,hPos,hOrd₀,hNo,hField,hControl,hAgree₀,hInit⟩ :=
    H.exists_frozen_forced_pair hη hD tent_lipschitzWith hBf hw₀ hTerminal i Horizon
  have hOrd (z : Ω') (r x : ℝ) (hr : r ∈ Icc s Horizon) : VMinus.field z r x ≤ VPlus.field z r x :=
    hOrd₀ z r x hr (hs.trans_le hr.1)
  have hAgree (x : ℝ) : (fun z => VPlus.field z s x) =ᵐ[Q] fun z => VMinus.field z s x :=
    hAgree₀ s hs le_rfl x
  have hSupP := H.frozen_control_support VPlus i true hSupp (fun z r x hr => (hControl z r x hr).1)
  have hSupM := H.frozen_control_support VMinus i false hSupp (fun z r x hr => (hControl z r x hr).2)
  have hIP := (VPlus.integrableSource_of_support hη.le hSupP).1
  have hIM := (VMinus.integrableSource_of_support hη.le hSupM).1
  have hc : 0 < c := by
    have hh := selectedOccupationLower_pos p w hl hC hwi hw₀ hwpos
    dsimp [c]
    unfold tilt
    positivity
  have hB' : 0 ≤ B' := by
    have hSqrt : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2 (by norm_num)
    have hden : 0 < 1 - (Real.sqrt 2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hSqrt)
    have hC₀ : 0 ≤ C' := mul_nonneg (Real.exp_nonneg _) hC.le
    exact mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _)
      (add_nonneg hC₀ (div_nonneg (Real.sqrt_nonneg _) hden.le)))
  have hF (e : Signs slots) := (U e).field_predictable
  have hC' (e : Signs slots) := (U e).control_predictable
  have hSel (e : Signs slots) := F.filtration.le s _ (policy i (H.state e i)).selected_measurable
  have hCtr (e : Signs slots) : Measurable (policy i (H.state e i)).center :=
    (policy i (H.state e i)).center_measurable.mono (F.filtration.le s) le_rfl
  obtain ⟨hGate,hZi,hZB⟩ := canonical_selected_forced_prefix_bound F hη N p β K hMesh hDepth hl hC
    hα hcmp hF i false hSel hCtr hu J hEP
  obtain ⟨hEeq, _, _⟩ := H.frozen_selected_prefix_moment VMinus i false N (2*α)
    (fun r hr x => (hField r hr x).mono fun _ h => h.2) ht le_rfl hZi
  have hE : Q E = P (q i).selected := hEeq.trans hGate
  have hBound (r : ℝ) (hr : r ∈ Icc s t) (e : Signs slots) :=
    J.terminal_slot_signed_mass_le p.mesh_pos hD i e (fun j => (q j).selected_measurable)
      (fun j => (q j).center_measurable) hwm hw₀ hunit hu hF hC' hr
  have hGain (b : Bool) := canonical_selected_forced_source_gain F hη hD N p β K hl hC hb
    hwi hwm hw₀ hSupp hB hwB hunit hsmall hLarge hF hC' i b hSel hu J hEP
  have hGate' (b : Bool) : (fairSigns slots).prod P
      {z | z.2 ∈ (policy i (H.state (forceSign z.1 i b) i)).selected} = P (q i).selected := by
    have hEq : {z : Signs slots × Ω | z.2 ∈ (policy i (H.state (forceSign z.1 i b) i)).selected} =
        {z | z.2 ∈ (policy i (H.state (forceSign z.1 i false) i)).selected} := by
      ext z
      simp only [mem_setOf_eq, H.forced_proposals_eq z.1 i b false]
    rw [hEq]
    exact hGate
  have hGain' (b : Bool) : c * p.mesh * ((fairSigns slots).prod P).real
      {z | z.2 ∈ (policy i (H.state (forceSign z.1 i b) i)).selected} ≤
      signValue b * ∫ z in {z | z.2 ∈ (policy i (H.state (forceSign z.1 i b) i)).selected},
        (∫ r in s..t, ∫ x, (U (forceSign z.1 i b)).source z.2 r x) ∂(fairSigns slots).prod P := by
    have h := hGain b
    rw [measureReal_def, hGate' b]
    exact h
  have hQEP : Q E ≠ 0 := fun he => hEP (hE.symm.trans he)
  have hInitP (x : ℝ) : ∀ᵐ z ∂Q, VPlus.field z 0 x = tent x :=
    ae_of_all _ fun z => (hInit z x).1
  have hInitM (x : ℝ) : ∀ᵐ z ∂Q, VMinus.field z 0 x = tent x :=
    ae_of_all _ fun z => (hInit z x).2
  obtain ⟨hg, hProb, hWi⟩ := H.frozen_canonical_initial_event hη.le hD hw₀ hSupp continuous_tent.measurable
    (continuous_tent.integrable_of_hasCompactSupport tent_hasCompactSupport) hBf VPlus VMinus i
    hγ₀ hγ hc hB' hInitP hInitM hField hControl hIP hIM hs hQEP hPos
    (fun z r x hr => hOrd z r x ⟨hr.1,hr.2.trans hHan⟩) hAgree hBound hGain' hZi
    hZB (le_max_left _ _) (le_max_right _ _)
  refine ⟨VPlus,VMinus,hPos,hOrd,hNo,hField,hControl,hInit,hg,?_,hWi⟩
  have hMass : Q.real E = P.real (q i).selected := congrArg ENNReal.toReal hE
  rwa [hMass] at hProb

end SBM
