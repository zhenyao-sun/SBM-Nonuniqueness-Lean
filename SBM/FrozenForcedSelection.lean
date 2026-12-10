import SBM.FrozenForcedSourceTransport

open MeasureTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Read the actual fair-sign auxiliary sample in the sign-first
order used by the exact chronological laws. -/
theorem measurePreserving_auxiliary_signFirst (n : ℕ) :
    MeasurePreserving (fun z : AuxiliarySample P (fairSigns n) => (auxiliarySnd z, auxiliaryFst z))
      (auxiliaryMeasure P (fairSigns n)) ((fairSigns n).prod P) := by
  have hPair : MeasurePreserving
      (fun z : AuxiliarySample P (fairSigns n) => (auxiliaryFst z, auxiliarySnd z))
      (auxiliaryMeasure P (fairSigns n)) (P.prod (fairSigns n)) :=
    ⟨measurePreserving_auxiliary_fst.measurable.prodMk measurePreserving_auxiliary_snd.measurable,
      auxiliary_joint_law⟩
  exact (Measure.measurePreserving_swap (μ := P) (ν := fairSigns n)).comp hPair

end SBM

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F}
variable {w : ℝ → ℝ} {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs n → RegularizedReplayState W η d}

/-- Opposite signs at the current slot have the same actual selected
event and center, because the two histories before that slot agree. -/
theorem forced_proposals_eq
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (e : Signs n) (i : Fin n) (b b' : Bool) :
    proposal i (H.state (forceSign e i b) i) =
      proposal i (H.state (forceSign e i b') i) := by
  congr 1
  apply H.agrees_before _ _ i
  intro k hk
  have hki : k ≠ i := fun h => hk.ne (congrArg Fin.val h)
  simp only [forceSign, Function.update_of_ne hki]

/-- Changing the current sign preserves the proposal read before it. -/
theorem forced_proposal_eq_current
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (e : Signs n) (i : Fin n) (b : Bool) :
    proposal i (H.state (forceSign e i b) i) = proposal i (H.state e i) := by
  congr 1
  apply H.agrees_before _ _ i
  intro k hk
  have hki : k ≠ i := fun h => hk.ne (congrArg Fin.val h)
  simp only [forceSign, Function.update_of_ne hki]

/-- The common selection gate belongs to the starting filtration
of the fair-sign auxiliary white noise. -/
theorem forced_gate_measurable
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (i : Fin n) (b : Bool) :
    let s := sourceGridClock m i
    let G := F.withAuxiliary (fairSigns n)
    MeasurableSet[G.filtration s] {z : AuxiliarySample P (fairSigns n) |
      auxiliaryFst z ∈ (proposal i (H.state (forceSign (auxiliarySnd z) i b) i)).selected} := by
  intro s G
  let E (e : Signs n) := (proposal i (H.state (forceSign e i b) i)).selected
  have hs : 0 ≤ s := by
    dsimp [s]
    induction i.val with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg ih hm.le
  have hSeed : Measurable[G.filtration s] auxiliarySnd :=
    (F.measurable_auxiliary_seed (ν := fairSigns n)).mono (G.filtration.mono hs) le_rfl
  have hBase := F.measurable_auxiliary_fst_filtration (ν := fairSigns n) s
  have hUnion : {z : AuxiliarySample P (fairSigns n) | auxiliaryFst z ∈ E (auxiliarySnd z)} =
      ⋃ e : Signs n, (auxiliarySnd ⁻¹' {e}) ∩ (auxiliaryFst ⁻¹' E e) := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · exact fun h => ⟨auxiliarySnd z, rfl, h⟩
    · rintro ⟨e,he,h⟩
      rwa [he]
  change MeasurableSet[G.filtration s] {z | auxiliaryFst z ∈ E (auxiliarySnd z)}
  rw [hUnion]
  exact MeasurableSet.iUnion fun e =>
    (hSeed (measurableSet_singleton e)).inter (hBase (proposal i (H.state (forceSign e i b) i)).selected_measurable)

/-- The canonical proposal center is measurable at the starting time
on the common base and fair-sign auxiliary space. -/
theorem selected_center_measurable
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (i : Fin n) :
    let s := sourceGridClock m i
    let G := F.withAuxiliary (fairSigns n)
    Measurable[G.filtration s] (fun z => (proposal i (H.state (auxiliarySnd z) i)).center (auxiliaryFst z)) := by
  intro s G
  have hs : 0 ≤ s := by
    dsimp [s]
    induction i.val with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg ih hm.le
  have hSeed : Measurable[G.filtration s] auxiliarySnd :=
    (F.measurable_auxiliary_seed (ν := fairSigns n)).mono (G.filtration.mono hs) le_rfl
  have hBase := F.measurable_auxiliary_fst_filtration (ν := fairSigns n) s
  have hq (e : Signs n) := (proposal i (H.state e i)).center_measurable
  have hX : @Measurable (Signs n × Ω) ℝ
      ((inferInstance : MeasurableSpace (Signs n)).prod (F.filtration s)) _
      (fun z => (proposal i (H.state z.1 i)).center z.2) := by
    letI : MeasurableSpace Ω := F.filtration s
    exact measurable_from_prod_countable_right hq
  exact hX.comp (hSeed.prodMk hBase)

end SBM.RegularizedFiniteReplayHistory
