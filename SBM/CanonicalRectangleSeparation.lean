import SBM.CanonicalActualSlotResponse
import SBM.CanonicalReplayRectangleLower
import SBM.ReplayObservationMoments
import SBM.CanonicalReplaySelectionFrequency

open Filter Set MeasureTheory ProbabilityTheory
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionSampler SBM.SelectionPacking
open SBM.SelectionProtocolGrid SBM.SelectionLimit

namespace SBM

noncomputable def canonicalRectangleSeparationConstant (low high c κ delay : ℝ) : ℝ :=
  (1/2)*delay*((low/2*((2*low)^2/96))^2/(6*(high/(c*delay^(1+κ)))))

theorem canonicalRectangleSeparationConstant_pos {low high c κ delay : ℝ}
    (hLow : 0 < low) (hHigh : 0 < high) (hc : 0 < c) (hH : 0 < delay) :
    0 < canonicalRectangleSeparationConstant low high c κ delay := by
  unfold canonicalRectangleSeparationConstant
  positivity

private theorem measurable_frozenResponse_fixed_time
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} {W : WhiteNoise F}
    {η m D RX : ℝ} {hm : 0 < m} {w : ℝ → ℝ} {n : ℕ} {hw : Measurable w}
    {hunit : (∫ y, w y ^ 2) = 1} {d : BoundedPredictableField F}
    {policy : ∀ k, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m k) RX}
    {U : Signs n → RegularizedReplayState W η d}
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit policy U)
    (k : Fin n) (N : ℕ) (α γ low high c κ θ : ℝ) {Y : ℝ → ℝ} (hY : Measurable Y) (t : ℝ) :
    Measurable (fun z : (Signs n × Ω) × ℝ => H.frozenResponseTest k N α γ low high c κ θ Y z.1 t z.2) := by
  have hMap : Measurable (fun z : (Signs n × Ω) × ℝ => (z.1,(t,z.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  exact (H.frozenResponseTest_measurable k N α γ low high c κ θ hY).comp hMap

variable [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
variable [∀ N : ℕ, MeasurableSpace (FieldGrid (tentGridSize N))]
variable [∀ N : ℕ, BorelSpace (FieldGrid (tentGridSize N))]

set_option maxHeartbeats 2600000 in
/-- The actual canonical replay has a positive rectangular separation
bound from the active slots and the genuine retained frequency. -/
theorem canonical_replay_rectangle_separation
    {η D : ℝ} (hη : 0 < η) (N : ℕ) (hN : 2 ≤ N)
    (p : ProposalParameters) {β K α γ θ κ c delay freq : ℝ}
    (hMesh : p.mesh = dyadicRadius N) (hθ : 0 ≤ θ)
    (hc : 0 < c) (hDelay : 0 < delay) (hSmall : delay < 1/3) (hmDelay : p.mesh < delay)
    {w : ℝ → ℝ} (hwm : Measurable w) (hunit : (∫ y, w y ^ 2) = 1)
    (hLow : 0 < canonicalResponseLow p D w) (hHigh : 0 < canonicalResponseHigh p D α γ w)
    (hSlots : ∀ j : Fin (tentGridSize N),
      CanonicalSelectedSlotResponse (D := D) hη N p β K α γ θ κ c delay w hwm hunit j)
    (hRetained : let n := tentGridSize N
      let G := screenedKernel p.depth p.mesh_pos p.gaussianWeight_pos p.strength_pos
        p.lowerScreen p.upperScreen p.exponent
      freq ≤ ∫ z, gridMass p.mesh
          (gridAccepted (sampledProposal G n) (sampledLocation G n) n p.mesh β K z)
        ∂(canonicalRegularizedGridLaw N hη).prod (uniformGrid n)) :
    CanonicalReplayRectangleLower (D := D) hη N p β K w hwm hunit
      (canonicalRectangleSeparationConstant (canonicalResponseLow p D w)
        (canonicalResponseHigh p D α γ w) c κ delay * freq) := by
  classical
  unfold CanonicalReplayRectangleLower
  intro n schedule slots ν F₀ W₀ F₁ W₁ P Ω u hu uniform hUniform q d policy U hist L R J hL hR
  let active : Fin n ↪ Fin slots :=
    ⟨fun j => ⟨schedule.slot j,schedule.strictMono_slot j.isLt⟩,
      fun _ _ h => Fin.ext (schedule.strictMono_slot.injective (congrArg Fin.val h))⟩
  let a (j : Fin n) := sourceGridClock p.mesh ((active j).val+1)
  let psel (j : Fin n) := P.real (q (active j)).selected
  let low := canonicalResponseLow p D w
  let high := canonicalResponseHigh p D α γ w
  let d₀ := low/2*((2*low)^2/96)
  let C₀ := high/(c*delay^(1+κ))
  let d₁ := d₀^2/(6*C₀)
  have hd₀ : 0 < d₀ := by dsimp [d₀,low]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀,high]; positivity
  have hd₁ : 0 ≤ d₁ := by dsimp [d₁]; positivity
  have hNorm : (n : ℝ)*p.mesh = 1/4 := by
    rw [hMesh]
    exact dyadic_grid_normalized N hN
  have hClock (j : Fin n) : 1 ≤ a j+delay ∧ a j+2*delay ≤ 3 := by
    have he : a j = gridTime p.mesh j + p.mesh := by
      change sourceGridClock p.mesh (schedule.slot j) + p.mesh = _
      rw [show sourceGridClock p.mesh (schedule.slot j) = gridTime p.mesh j by
        simpa only [hMesh] using RegularizedProposalSchedule.dyadic_clock N j.val]
    have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
    have hGrid : 1 ≤ gridTime p.mesh j ∧ gridTime p.mesh j ≤ 2 := by
      unfold gridTime
      refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) p.mesh_pos.le),?_⟩
      have hh := mul_le_mul_of_nonneg_right hj.le p.mesh_pos.le
      linarith only [hNorm,hh]
    rw [he]
    exact ⟨by linarith [hGrid.1,p.mesh_pos],by linarith [hGrid.2]⟩
  obtain ⟨hu', hFreq⟩ := exists_canonicalReference_selection_frequency hη N p hMesh β K
  have hFreq' : freq ≤ p.mesh*∑ j,psel j := hRetained.trans (by simpa only using hFreq.le)
  have hM (e : Signs slots) : Measurable (fun z : Ω × SpaceTime => (U e).field z.1 z.2.1 z.2.2) :=
    (U e).field_predictable.mono F₀.predictable_le le_rfl
  have hBox : ∀ᵐ z ∂separationRectangleMeasure, z.1 ∈ Ioc (1 : ℝ) 3 :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => ae_of_all _ fun _ => h)
  have h₂ (e : Signs slots) : MemLp (fun z : Ω × SpaceTime => (U e).field z.1 z.2.1 z.2.2) 2
      (P.prod separationRectangleMeasure) := by
    obtain ⟨M,hM₀,hMom⟩ := (U e).moments 3
    exact memLp_observation_of_uniform_square (hM e) (hBox.mono fun z h => hMom z h.2)
  have h₂Slice (e : Signs slots) (t : ℝ) : MemLp (fun z : Ω × ℝ => (U e).field z.1 t z.2) 2
      (P.prod separationSpaceMeasure) := by
    obtain ⟨M,_,hMom⟩ := (U e).moments t
    exact memLp_observation_of_uniform_square
      ((hM e).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      (ae_of_all _ fun x => hMom (t,x) le_rfl)
  let Q := (fairSigns slots).prod P
  let energy (k : Fin slots) (t : ℝ) := ∫ z : (Signs slots × Ω) × ℝ,
    (branchDifference slots k.val (fun e => (U e).field z.1.2 t z.2) z.1.1)^2 ∂Q.prod separationSpaceMeasure
  have hEnergy (j : Fin n) (s : ℝ) (hs : s ∈ Icc delay (2*delay)) :
      d₁*(p.mesh*psel j) ≤ energy (active j) (a j+s) := by
    by_cases hsel : P (q (active j)).selected = 0
    · have hzero : psel j = 0 := by simp [psel,measureReal_def,hsel]
      rw [hzero,mul_zero,mul_zero]
      exact integral_nonneg fun _ => sq_nonneg _
    have h := hSlots j hu U hist J hsel
    obtain ⟨Y,hY,hYB,hGood,hGoodU,hBound⟩ := h
    obtain ⟨hResp,hSurvive⟩ := hBound s hs
    let k := active j
    let t := a j+s
    let test (z : (Signs slots × Ω) × ℝ) :=
      hist.frozenResponseTest k N (2*α) γ low high c κ θ Y z.1 t z.2
    let gate := {z | hist.frozenResponseGate k N (2*α) γ low high c κ z t}
    let good := hist.frozenGoodScreen k N (2*α) γ low high
    change ((2*low)^2/96)*psel j ≤ Q.real good at hGood
    change Q.real good ≤ psel j at hGoodU
    change Q.real gate ≤ (C₀*p.mesh)*Q.real good at hSurvive
    have hCutBounds (z : (Signs slots × Ω) × ℝ) : |test z| ≤ 1 := by
      obtain ⟨h0,h1⟩ := hist.frozenResponseTest_bounds k N (2*α) γ low high c κ θ Y z.1 t z.2
      rwa [abs_of_nonneg h0]
    have hGate₀ (z : (Signs slots × Ω) × ℝ) (hz : z.1 ∉ gate) : test z = 0 := by
      have hn : ¬hist.frozenResponseGate k N (2*α) γ low high c κ z.1 t := hz
      simp only [test,RegularizedFiniteReplayHistory.frozenResponseTest,if_neg hn]
    have ht : a j ≤ t := le_add_of_nonneg_right (hDelay.le.trans hs.1)
    have hTime : p.mesh+(t-a j) ≤ 1 := by dsimp [t]; linarith [hs.2]
    have hZeroOn (z : Signs slots × Ω) (x : ℝ) (hx : x ∉ Icc (-3 : ℝ) 3) : test (z,x) = 0 :=
      hist.frozenResponseTest_zero_off_box k N (2*α) γ low high c κ θ hYB hθ z t x ht hTime
        (lt_of_not_ge fun h => hx (abs_le.mp h))
    have hPair : d₀*(p.mesh*psel j) ≤ ∫ z, (∫ x in Icc (-3 : ℝ) 3,
        test (z,x)*((U (forceSign z.1 k true)).field z.2 t x-(U (forceSign z.1 k false)).field z.2 t x)) ∂Q := by
      have hp : 0 ≤ low*p.mesh/2 := div_nonneg (mul_nonneg hLow.le p.mesh_pos.le) zero_le_two
      calc
        d₀*(p.mesh*psel j) = (low*p.mesh/2)*(((2*low)^2/96)*psel j) := by dsimp only [d₀]; ring
        _ ≤ (low*p.mesh/2)*Q.real good := mul_le_mul_of_nonneg_left hGood hp
        _ ≤ ∫ z, (∫ x : ℝ,
            test (z,x)*((U (forceSign z.1 k true)).field z.2 t x-(U (forceSign z.1 k false)).field z.2 t x)) ∂Q :=
          hResp
        _ = _ := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => (setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun x hx => by simp only [hZeroOn z x hx,zero_mul])).symm
    have hGateSize : Q.real gate ≤ C₀*(p.mesh*psel j) := calc
      Q.real gate ≤ (C₀*p.mesh)*Q.real good := hSurvive
      _ ≤ (C₀*p.mesh)*psel j := mul_le_mul_of_nonneg_left hGoodU (mul_nonneg hC₀.le p.mesh_pos.le)
      _ = _ := mul_assoc _ _ _
    have hMgate : MeasurableSet gate := (measurable_id.prodMk measurable_const)
      (hist.frozenResponseGate_measurable k N (2*α) γ low high c κ)
    have hMtest : Measurable test :=
      measurable_frozenResponse_fixed_time hist k N (2*α) γ low high c κ θ hY t
    exact scalar_replay_slice_energy k (fun e z x => (U e).field z t x)
      (fun e => (hM e).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      (fun e => h₂Slice e t) test hMtest
      (fun e e' he z x => hist.frozenResponseTest_eq_of_prefix k N (2*α) γ low high c κ θ Y he z t x)
      hMgate hCutBounds hGate₀ p.mesh_pos.le ENNReal.toReal_nonneg hd₀ hC₀ hGateSize hPair
  have hSep := scalar_finite_replay_separation (fun e z t x => (U e).field z t x) hM h₂
    active hDelay hd₁ a hClock psel hFreq' (fun j => (ae_restrict_mem measurableSet_Ioc).mono
      fun s hs => hEnergy j s (Ioc_subset_Icc_self hs))
  let S := (fairSigns slots).prod (fairSigns slots)
  let P' := auxiliaryMeasure P (replayPairSeedLaw slots)
  have hSeed : replayPairSeedLaw slots = S := rfl
  let unseed (z : AuxiliarySample P (replayPairSeedLaw slots)) := (auxiliaryFst z,auxiliarySnd z)
  have hUnseed : MeasurePreserving unseed P' (P.prod S) := by
    rw [← hSeed]
    exact ⟨measurePreserving_auxiliary_fst.measurable.prodMk measurePreserving_auxiliary_snd.measurable,
      auxiliary_joint_law⟩
  have hPermute : MeasurePreserving
      (fun z : AuxiliarySample P (replayPairSeedLaw slots) × SpaceTime =>
        ((auxiliaryFst z.1,z.2),auxiliarySnd z.1)) (P'.prod separationRectangleMeasure)
      ((P.prod separationRectangleMeasure).prod S) :=
    (measurePreserving_prodAssoc P separationRectangleMeasure S).symm.comp
      (((MeasurePreserving.id P).prod (Measure.measurePreserving_swap (μ := S) (ν := separationRectangleMeasure))).comp
        ((measurePreserving_prodAssoc P S separationRectangleMeasure).comp
          (hUnseed.prod (MeasurePreserving.id _))))
  let dist (z : (Ω × SpaceTime) × (Signs slots × Signs slots)) :=
    ((U z.2.1).field z.1.1 z.1.2.1 z.1.2.2-(U z.2.2).field z.1.1 z.1.2.1 z.1.2.2)^2
  let eval (z : (Ω × SpaceTime) × Signs slots) := (U z.2).field z.1.1 z.1.2.1 z.1.2.2
  have hEval : Measurable eval := measurable_from_prod_countable_left (f := eval) hM
  have hDist : Measurable dist :=
    ((hEval.comp (measurable_fst.prodMk measurable_snd.fst)).sub
      (hEval.comp (measurable_fst.prodMk measurable_snd.snd))).pow_const 2
  have he := integral_map (μ := P'.prod separationRectangleMeasure) hPermute.measurable.aemeasurable
    (f := dist) (by rw [hPermute.map_eq]; exact hDist.aestronglyMeasurable)
  rw [hPermute.map_eq] at he
  refine hSep.trans (he.trans_le ?_)
  apply le_of_eq
  unfold replayRectangleDistance
  apply integral_congr_ae
  have hTime : ∀ᵐ z ∂P'.prod separationRectangleMeasure, 0 < z.2.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd.fst)).2
      (ae_of_all _ fun _ => hBox.mono fun _ h => zero_lt_one.trans h.1)
  filter_upwards [hTime] with z hz
  simp only [dist,hL _ _ _ hz,hR _ _ _ hz]

end SBM
