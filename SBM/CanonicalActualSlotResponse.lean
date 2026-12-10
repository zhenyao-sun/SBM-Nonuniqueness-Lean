import SBM.ActualReplayCellResponse
import SBM.CanonicalActualInitialSlot
import SBM.CanonicalSelectedResponseBudget
import SBM.SelectionProtocolGrid

open Filter Set MeasureTheory ProbabilityTheory
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionSampler SBM.SelectionPacking
open SBM.SelectionInitialScreens SBM.SelectionInitialLocalization SBM.SelectionProtocolGrid
open SBM.SelectionSourceBudget SBM.SelectionSignedSourceMass

namespace SBM

noncomputable def canonicalResponseLow (p : ProposalParameters) (D : ℝ) (w : ℝ → ℝ) : ℝ :=
  tilt D * (selectedOccupationLower p w / 2)

noncomputable def canonicalResponseHigh (p : ProposalParameters) (D α γ : ℝ) (w : ℝ → ℝ) : ℝ :=
  let c := canonicalResponseLow p D w
  let C := Real.exp (2*p.gaussianWeight) * p.upperScreen
  let B := (3/2) * (Real.exp (2*α) * (C + Real.sqrt C / (1 - (Real.sqrt 2)⁻¹)))
  max (4 * (2 * Real.exp γ * localizationConstant γ + 1) / ((2*c/2)^2/12))
    (4 * (B + 1) / ((2*c/2)^2/12))

noncomputable def canonicalResponseSourceBound (β K : ℝ) : ℝ := max (1/2) ((2*K)*14^β)

/-- The actual canonical dyadic slot response, on the original
base/sign product that will be used for the Hilbert projection. -/
noncomputable def CanonicalSelectedSlotResponse
    {η D : ℝ} (hη : 0 < η) (N : ℕ) (p : ProposalParameters) (β K α γ θ κ c delay : ℝ)
    (w : ℝ → ℝ) (hwm : Measurable w) (hunit : (∫ y, w y ^ 2) = 1) (j : Fin (tentGridSize N)) : Prop :=
  let n := tentGridSize N
  let schedule := RegularizedProposalSchedule.dyadic N
  let slots := schedule.slot n
  let i : Fin slots := ⟨schedule.slot j, schedule.strictMono_slot j.isLt⟩
  let ν := uniformGrid n
  let F := gaussianNoiseBasis.withAuxiliary ν
  let W := canonicalWhiteNoise.withAuxiliary ν
  let P := auxiliaryMeasure gaussianNoiseMeasure ν
  let Ω := AuxiliarySample gaussianNoiseMeasure ν
  let u := canonicalRegularizedTent hη ∘ (auxiliaryFst : Ω → _)
  ∀ hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2),
  let uniform (k : ℕ) := gridUniformAt (n := n) k ∘ (auxiliarySnd : Ω → GridUniforms n)
  let hUniform (k : ℕ) := (measurable_gridUniformAt (n := n) k).comp
    (gaussianNoiseBasis.measurable_auxiliary_seed (ν := ν))
  let q (k : ℕ) := p.regularizedProposal schedule β K n u hu uniform hUniform k
  let d := BoundedPredictableField.tentHeat F
  let policy (k : ℕ) (V : RegularizedReplayState W η d) :=
    p.regularizedProposal schedule β K n V.field V.field_predictable uniform hUniform k
  ∀ (U : Signs slots → RegularizedReplayState W η d)
    (H : RegularizedFiniteReplayHistory W η p.mesh D 1 p.mesh_pos d w slots hwm hunit policy U),
  RegularizedCanonicalSlotAlignment W P η p.mesh D u w slots
    (fun k => (q k).selected) (fun k => (q k).center)
    (fun e k => (policy k (H.state e k)).selected) (fun e k => (policy k (H.state e k)).center)
    (fun e => (U e).field) (fun e => (U e).control) →
  P (q i).selected ≠ 0 →
  let a := sourceGridClock p.mesh (i.val+1)
  let μ := (fairSigns slots).prod P
  let low := canonicalResponseLow p D w
  let high := canonicalResponseHigh p D α γ w
  let G := H.frozenGoodScreen i N (2*α) γ low high
  ∃ Y : ℝ → ℝ, Measurable Y ∧ (∀ x, |Y x| ≤ 1) ∧
    ((2*low)^2/96)*P.real (q i).selected ≤ μ.real G ∧ μ.real G ≤ P.real (q i).selected ∧
    ∀ s ∈ Icc delay (2*delay), let t := a+s
      low*p.mesh/2*μ.real G ≤ (∫ p', (∫ x : ℝ,
        H.frozenResponseTest i N (2*α) γ low high c κ θ Y p' t x *
          ((U (forceSign p'.1 i true)).field p'.2 t x - (U (forceSign p'.1 i false)).field p'.2 t x)) ∂μ) ∧
      μ.real {p' | H.frozenResponseGate i N (2*α) γ low high c κ p' t} ≤
        ((high/(c*delay^(1+κ)))*p.mesh)*μ.real G

set_option maxHeartbeats 2200000 in
theorem canonical_actual_selected_slot_response
    {η D : ℝ} (hη : 0 < η) (hD : 0 < D) (N : ℕ) (hN : 2 ≤ N)
    (p : ProposalParameters) {β K α γ θ κ c ξ delay : ℝ}
    (hβ : 0 ≤ β) (hK : 0 ≤ K) (hθ : θ ≤ 1/2)
    (hMesh : p.mesh = dyadicRadius N) (hDepth : N ≤ p.depth)
    (hl : 0 < p.lowerScreen) (hC : 0 < p.upperScreen) (hb : p.gaussianWeight ≤ 1/8)
    (hα : 0 < α) (hcmp : (2*p.gaussianWeight)*(1+2*α) ≤ α)
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 1/8)
    (hDelay : 0 < delay) (hDelay' : delay < 1/3) (hmDelay : p.mesh < delay)
    (hηm : η / Real.sqrt p.mesh ≤ ξ)
    {w : ℝ → ℝ} (hwi : Integrable w) (hwm : Measurable w) (hw₀ : ∀ y, 0 ≤ w y)
    (hwpos : ∀ y ∈ Icc (-1 : ℝ) 1, 0 < w y)
    (hSupp : ∀ y, 2 < |y| → w y = 0) {B : ℝ} (hB : 0 ≤ B) (hwB : ∀ y, |w y| ≤ B)
    (hunit : (∫ y, w y ^ 2) = 1)
    (hsmall : η / Real.sqrt p.mesh ≤ selectedHeatLower p / 8)
    (hLarge : 2 * (Real.sqrt (selectedOccupationSecond p w) *
      Real.sqrt (1+selectedOccupationSecond p w)) ≤ selectedOccupationLower p w * D)
    (hProtocol : let ν := uniformGrid (tentGridSize N)
      let slots := (RegularizedProposalSchedule.dyadic N).slot (tentGridSize N)
      SelectedCellResponse ((canonicalWhiteNoise.withAuxiliary ν).withAuxiliary (fairSigns slots))
        (γ/16) (2*α) β θ κ (canonicalResponseLow p D w) (canonicalResponseHigh p D α γ w)
        (canonicalResponseSourceBound β K) c ξ delay)
    (j : Fin (tentGridSize N)) :
    CanonicalSelectedSlotResponse (D := D) hη N p β K α γ θ κ c delay w hwm hunit j := by
  unfold CanonicalSelectedSlotResponse
  intro n schedule slots i ν F W P Ω u hu uniform hUniform q d policy U H J hEP
    a μ low high G
  have hClock (k : ℕ) : sourceGridClock p.mesh (schedule.slot k) = gridTime p.mesh k := by
    simpa only [hMesh] using RegularizedProposalSchedule.dyadic_clock N k
  have hmN : p.mesh = frozenGrowthScale N N := hMesh.trans (frozenGrowthScale_eq_dyadicRadius N N le_rfl).symm
  have hm₁ : p.mesh ≤ 1 := by
    rw [hmN]
    simpa [frozenGrowthScale] using frozenGrowthScale_antitone N (Nat.zero_le N)
  have hS : 0 < sourceGridClock p.mesh i := by
    change 0 < sourceGridClock p.mesh (schedule.slot j)
    rw [hClock]
    unfold gridTime
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) p.mesh_pos.le)
  have ha : 0 < a := add_pos hS p.mesh_pos
  let T := a+1-p.mesh
  have haT : a ≤ T := by dsimp [T]; linarith
  have hEnd : sourceGridClock p.mesh (i.val+1) ≤ T := haT
  have hInitial : CanonicalFrozenInitialSlot (D := D) hη N p β K α γ w hwm hunit i T :=
    exists_canonical_actual_initial_slot hη hD N p β K hMesh hDepth hl hC hb hα hcmp hγ₀ hγ
      hwi hwm hw₀ hwpos hSupp hB hwB hunit hsmall hLarge i T hEnd
  obtain ⟨VP,VM,hPos,hOrd,hNo,hField,hControl,hInit,hG,hProb,hLoc⟩ := hInitial hu U H J hEP
  have hBf (x : ℝ) : |tent x| ≤ 1 := (abs_of_nonneg (tent_nonneg x)).trans_le (tent_le_one x)
  have hTermPos : ∀ e r, 0 < r → ∀ x, ∀ᵐ ω ∂P, 0 ≤ (U e).field ω r x :=
    J.field_ae_nonnegative (fun r hr x => canonical_regularized_reference_nonnegative hη hr x)
      (fun e r x => ((U e).field_predictable.mono F.predictable_le le_rfl).comp
        (measurable_id.prodMk (measurable_const (a := (r,x)))))
  let Hbox := sourceGridClock p.mesh slots
  have hBox : a ≤ Hbox := by
    change sourceGridClock p.mesh (i.val+1) ≤ sourceGridClock p.mesh slots
    rw [sourceGridClock_eq_mul,sourceGridClock_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) p.mesh_pos.le
  let Rbox := 1+2*Real.sqrt p.mesh
  have hTP := H.frozen_control_support VP i true hSupp (fun z r x hr => (hControl z r x hr).1)
  have hTM := H.frozen_control_support VM i false hSupp (fun z r x hr => (hControl z r x hr).2)
  have hVP (z : AuxiliarySample P (fairSigns slots)) (r x : ℝ) (hr : 0 < r)
      (hw : (r,x) ∉ Ioc 0 a ×ˢ Icc (-Rbox) Rbox) : VP.control z r x = 0 := by
    by_cases ht : a < r
    · exact (hNo z r x ht).1
    · exact hTP z r x hr (fun h => hw ⟨⟨hr,le_of_not_gt ht⟩,h.2⟩)
  have hVM (z : AuxiliarySample P (fairSigns slots)) (r x : ℝ) (hr : 0 < r)
      (hw : (r,x) ∉ Ioc 0 a ×ˢ Icc (-Rbox) Rbox) : VM.control z r x = 0 := by
    by_cases ht : a < r
    · exact (hNo z r x ht).2
    · exact hTM z r x hr (fun h => hw ⟨⟨hr,le_of_not_gt ht⟩,h.2⟩)
  obtain ⟨Y,hY,hFin,hYB,hNear⟩ := exists_center_quantization (Real.sqrt_pos.mpr p.mesh_pos)
  let Q := auxiliaryMeasure P (fairSigns slots)
  let E := {z : AuxiliarySample P (fairSigns slots) | z.1 ∈ (policy i (H.state z.2 i)).selected}
  have hE : MeasurableSet E := by
    have he := H.forced_gate_measurable i true
    exact (F.withAuxiliary (fairSigns slots)).filtration.le _ _
      (by simpa only [H.forced_proposal_eq_current] using he)
  have hEeq : Q E = P (q i).selected := by
    have hMP := measurePreserving_auxiliary_signFirst (P := P) slots
    have hRaw : MeasurableSet {z : Signs slots × Ω | z.2 ∈ (policy i (H.state z.1 i)).selected} := by
      have eq : {z : Signs slots × Ω | z.2 ∈ (policy i (H.state z.1 i)).selected} =
          ⋃ e : Signs slots, {e} ×ˢ (policy i (H.state e i)).selected := by
        ext z
        simp only [mem_setOf_eq,mem_iUnion,mem_prod,mem_singleton_iff]
        exact ⟨fun h => ⟨z.1,rfl,h⟩, fun ⟨e,he,h⟩ => he.symm ▸ h⟩
      rw [eq]
      exact MeasurableSet.iUnion fun e => (measurableSet_singleton e).prod
        (F.filtration.le _ _ (policy i (H.state e i)).selected_measurable)
    change Q ((fun z : AuxiliarySample P (fairSigns slots) => (auxiliarySnd z,auxiliaryFst z)) ⁻¹'
      {z | z.2 ∈ (policy i (H.state z.1 i)).selected}) = _
    rw [hMP.measure_preimage hRaw.nullMeasurableSet]
    have hSel (e : Signs slots) := F.filtration.le (sourceGridClock p.mesh i) _
      (policy i (H.state e i)).selected_measurable
    have hCtr (e : Signs slots) := (policy i (H.state e i)).center_measurable.mono
      (F.filtration.le (sourceGridClock p.mesh i)) le_rfl
    obtain ⟨hGate, _, _⟩ := canonical_selected_forced_prefix_bound F hη N p β K hMesh hDepth hl hC
      hα hcmp (fun e => (U e).field_predictable) i false hSel hCtr hu J hEP
    simpa only [H.forced_proposal_eq_current] using hGate
  let G' := {z : AuxiliarySample P (fairSigns slots) | z ∈ E ∧
    (∫ x, VP.field z a x-VM.field z a x) ∈ Icc (low*p.mesh) (high*p.mesh) ∧
    (∫ x, (VP.field z a x-VM.field z a x)*gapWeight (γ/2) (4*p.mesh) (H.frozenCenter i (z.2,z.1)) x)/p.mesh ≤ high ∧
    prefixScreen N (fun j => fieldDyadicScreen (2*α) (H.frozenCenter i (z.2,z.1)) j (VM.field z a)) ≤ high}
  have hG'Eq : G' = E ∩ {z |
      low*p.mesh ≤ (∫ x, VP.field z a x-VM.field z a x) ∧
      (∫ x, VP.field z a x-VM.field z a x) ≤ high*p.mesh ∧
      (∫ x, (VP.field z a x-VM.field z a x)*gapWeight (γ/2) (4*p.mesh)
        (H.frozenCenter i (z.2,z.1)) x)/p.mesh ≤ high ∧
      prefixScreen N (fun j => fieldDyadicScreen (2*α) (H.frozenCenter i (z.2,z.1)) j (VM.field z a)) ≤ high} := by
    ext z
    simp only [G',mem_setOf_eq,mem_inter_iff,mem_Icc,and_assoc]
  have hG' : MeasurableSet[(F.withAuxiliary (fairSigns slots)).filtration a] G' := by
    rw [hG'Eq]
    exact hG
  have hPG : ((2*low)^2/96)*P.real (q i).selected ≤ Q.real G' := by
    rw [hG'Eq]
    exact hProb
  have hIntG : ∀ᵐ z ∂Q, z ∈ G' →
      Integrable (fun x => (VP.field z a x-VM.field z a x)*gapWeight (γ/2) (4*p.mesh)
        (H.frozenCenter i (z.2,z.1)) x) := by
    have he : ∀ᵐ z ∂Q[|E], Integrable (fun x => (VP.field z a x-VM.field z a x)*gapWeight (γ/2)
        (4*p.mesh) (H.frozenCenter i (z.2,z.1)) x) := hLoc
    have hInv : (Q E)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top Q E)
    rw [ProbabilityTheory.cond,Measure.ae_smul_measure_iff hInv] at he
    exact ((ae_restrict_iff' hE).mp he).mono fun _ h hz => h hz.1
  have hVar (e : Signs slots) (k : Fin slots) : ∀ᵐ ω ∂P, signValue (e k) *
      (∫ r in sourceGridClock p.mesh k..sourceGridClock p.mesh k+p.mesh, ∫ x, (U e).source ω r x) ≤ p.mesh := by
    have hh := J.terminal_slot_signed_mass_le p.mesh_pos hD k e (fun k => (q k).selected_measurable)
      (fun k => (q k).center_measurable) hwm hw₀ hunit hu (fun e => (U e).field_predictable)
      (fun e => (U e).control_predictable) (show sourceGridClock p.mesh k + p.mesh ∈
        Icc (sourceGridClock p.mesh k) (sourceGridClock p.mesh k + p.mesh) from
          ⟨le_add_of_nonneg_right p.mesh_pos.le,le_rfl⟩)
    exact hh.mono fun _ hz => hz.2
  have hNorm : (n : ℝ)*p.mesh ≤ 1/4 := by
    rw [hMesh]
    exact (dyadic_grid_normalized N hN).le
  have hBud := RegularizedFiniteReplayHistory.selected_response_source_budgets p schedule β K n uniform hUniform H
    (fun _ hk => schedule.strictMono_slot hk) hClock hm₁ hβ hK hNorm hη.le hD hw₀ hSupp j hVar
  have hBudget : ∀ᵐ z ∂Q, z ∈ G' →
      let S (r x : ℝ) := max (-(U (forceSign z.2 i true)).source z.1 r x) 0 +
        max ((U (forceSign z.2 i false)).source z.1 r x) 0
      (∫ v in Ioc a T ×ˢ (univ : Set ℝ), |S v.1 v.2| ∂intensity) ≤ canonicalResponseSourceBound β K ∧
      ∀ r ∈ Icc a T, ∀ k ∈ ({2,4} : Set ℝ),
        (∫ v in Ioc a r ×ˢ {x : ℝ | |x-Y (H.frozenCenter i (z.2,z.1))| ≤ k*(p.mesh+(r-a))^θ},
            |S v.1 v.2| ∂intensity) ≤ canonicalResponseSourceBound β K*(p.mesh+(r-a))^(θ*β) := by
    filter_upwards [hBud] with z hz hGood
    have hNear' : |Y (H.frozenCenter i (z.2,z.1))-H.frozenCenter i (z.2,z.1)| ≤ Real.sqrt p.mesh :=
      (abs_sub_comm _ _).trans_le (hNear _ (abs_le.mp ((policy i (H.state z.2 i)).center_bound z.1)))
    have hTime : p.mesh+(T-a) ≤ 1 := by dsimp [T]; linarith
    refine ⟨(hz hGood.1 haT hTime hθ (by norm_num : (1 : ℝ) ≤ 4) hNear').1.trans (le_max_left _ _),
      fun r hr k hk => ?_⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hk
    have hK' : 1 ≤ k := by rcases hk with rfl | rfl <;> norm_num
    have hK'' : 2*(k+3) ≤ 14 := by rcases hk with rfl | rfl <;> norm_num
    have hKr : (2*K)*(2*(k+3))^β ≤ canonicalResponseSourceBound β K :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hK'' hβ) (by positivity)).trans (le_max_right _ _)
    exact ((hz hGood.1 hr.1 (by linarith [hr.2]) hθ hK' hNear').2).trans
      (mul_le_mul_of_nonneg_right hKr (Real.rpow_nonneg (add_nonneg p.mesh_pos.le (sub_nonneg.mpr hr.1)) _))
  have hfI : Integrable tent := continuous_tent.integrable_of_hasCompactSupport tent_hasCompactSupport
  have hResult := H.actual_frozen_cells_response tent_lipschitzWith hBf hη hfI i N (by omega)
    hmN ha rfl rfl hηm hDelay hDelay' hmDelay (show γ = 16*(γ/16) by ring)
    hProtocol VP VM hInit hField hControl hPos
    (fun r hr z x => hOrd z r x ⟨(le_add_of_nonneg_right p.mesh_pos.le).trans hr.1,hr.2⟩)
    hTermPos hBox hVP hVM (H.terminal_control_support hSupp) hY hFin hNear
    hG' hIntG hBudget hNo
  refine ⟨Y,hY,hYB,hPG.trans_eq hResult.1,?_,hResult.2⟩
  exact hResult.1.symm.trans_le ((measureReal_mono (show G' ⊆ E from fun _ h => h.1)).trans
    (congrArg ENNReal.toReal hEeq).le)

end SBM
