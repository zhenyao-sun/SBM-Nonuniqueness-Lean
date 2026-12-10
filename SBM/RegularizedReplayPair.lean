import SBM.RegularizedReplaySignChoice
import SBM.SelectionSignLaw

open MeasureTheory Set
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Fresh independent fair arrays for the two replays on the same base. -/
noncomputable def replayPairSeedLaw (n : ℕ) : Measure (Signs n × Signs n) :=
  (fairSigns n).prod (fairSigns n)

instance (n : ℕ) : IsProbabilityMeasure (replayPairSeedLaw n) := by
  unfold replayPairSeedLaw
  infer_instance

/-- The shared base and both sign arrays have the stated product law
on the completed pair space. -/
theorem replayPair_joint_law (n : ℕ) :
    (auxiliaryMeasure P (replayPairSeedLaw n)).map
      (fun z => (auxiliaryFst z, (auxiliarySnd z).1, (auxiliarySnd z).2)) =
      P.prod ((fairSigns n).prod (fairSigns n)) :=
  auxiliary_joint_law

/-- Each sign array and the common base have the same joint law. -/
theorem replayPair_base_sign_laws (n : ℕ) :
    (auxiliaryMeasure P (replayPairSeedLaw n)).map (fun z => ((auxiliarySnd z).1, auxiliaryFst z)) =
      (fairSigns n).prod P ∧
    (auxiliaryMeasure P (replayPairSeedLaw n)).map (fun z => ((auxiliarySnd z).2, auxiliaryFst z)) =
      (fairSigns n).prod P := by
  let T (z : AuxiliarySample P (replayPairSeedLaw n)) := (auxiliaryFst z, auxiliarySnd z)
  have hT : Measurable T :=
    measurePreserving_auxiliary_fst.measurable.prodMk measurePreserving_auxiliary_snd.measurable
  have h (r : Signs n × Signs n → Signs n) (hr : Measurable r) (hLaw :
      (replayPairSeedLaw n).map r = fairSigns n) :
      (auxiliaryMeasure P (replayPairSeedLaw n)).map (fun z => (r (auxiliarySnd z), auxiliaryFst z)) =
        (fairSigns n).prod P := by
    let U : Ω × (Signs n × Signs n) → Ω × Signs n := Prod.map id r
    have hU : Measurable U := measurable_id.prodMap hr
    calc
      _ = (((auxiliaryMeasure P (replayPairSeedLaw n)).map T).map U).map Prod.swap := by
        rw [Measure.map_map measurable_swap hU, Measure.map_map (measurable_swap.comp hU) hT]
        rfl
      _ = ((P.prod (replayPairSeedLaw n)).map U).map Prod.swap := by rw [auxiliary_joint_law]
      _ = (P.prod (fairSigns n)).map Prod.swap := by
        rw [← Measure.map_prod_map P _ measurable_id hr, Measure.map_id, hLaw]
      _ = _ := Measure.prod_swap
  exact ⟨h Prod.fst measurable_fst measurePreserving_fst.map_eq,
    h Prod.snd measurable_snd measurePreserving_snd.map_eq⟩

set_option maxHeartbeats 450000 in
/-- Place two copies of a finite chronological replay on the same
enlarged basis. The common base contains the noise and proposal seeds.
Each copy uses its own fair array, independent of the base and of the
other array. -/
theorem WhiteNoise.exists_regularizedReplayPair (W : WhiteNoise F) {η : ℝ}
    {d : BoundedPredictableField F} (n : ℕ) (U : Signs n → RegularizedReplayState W η d)
    (d' : BoundedPredictableField (F.withAuxiliary (replayPairSeedLaw n)))
    (hd : d'.val = d.val ∘ auxiliaryFst) :
    ∃ L R : RegularizedReplayState (W.withAuxiliary (replayPairSeedLaw n)) η d',
      (∀ z t x, 0 < t → L.field z t x = (U (auxiliarySnd z).1).field (auxiliaryFst z) t x) ∧
      (∀ z t x, 0 < t → R.field z t x = (U (auxiliarySnd z).2).field (auxiliaryFst z) t x) ∧
      (∀ z t x, 0 < t → L.control z t x = (U (auxiliarySnd z).1).control (auxiliaryFst z) t x) ∧
      (∀ z t x, 0 < t → R.control z t x = (U (auxiliarySnd z).2).control (auxiliaryFst z) t x) := by
  classical
  let ν := replayPairSeedLaw n
  let U' (i : Signs n) : RegularizedReplayState (W.withAuxiliary ν) η d' :=
    (U i).pullback measurePreserving_auxiliary_fst
      (fun t _ => F.measurable_auxiliary_fst_filtration (ν := ν) t) (fun _ => Filter.EventuallyEq.rfl) hd
  let e₀ : Signs n := fun _ => false
  have hS := F.measurable_auxiliary_seed (ν := ν)
  let L := RegularizedReplayState.initialBranch e₀ (fun z => (auxiliarySnd z).1)
    (measurable_fst.comp hS) U'
  let R := RegularizedReplayState.initialBranch e₀ (fun z => (auxiliarySnd z).2)
    (measurable_snd.comp hS) U'
  refine ⟨L, R, ?_, ?_, ?_, ?_⟩ <;> intro z t x ht <;>
    simp only [L, R, RegularizedReplayState.initialBranch, initialBranchField, if_pos ht,
      U', RegularizedReplayState.pullback, Function.comp_apply]

end SBM
