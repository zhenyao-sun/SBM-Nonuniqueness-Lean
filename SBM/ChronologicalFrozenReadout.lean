import SBM.RegularizedForcedSignBranches
import SBM.FrozenForcedSelection

open Filter MeasureTheory Set
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {d : BoundedPredictableField F}
variable {proposal : ∀ j, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m j) RX}
variable {U : Signs n → RegularizedReplayState W η d}

/-- Read the given forced sign only within its own frozen prefix. -/
noncomputable def frozenField
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (i : Fin n) (b : Bool) (e : Signs n) : Field Ω :=
  (H.state (forceSign e i b) (i.val+1)).field

theorem frozenField_eq_of_prefix
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (i : Fin n) (b : Bool) {e e' : Signs n} (he : ∀ j : Fin n, j.val < i.val → e j = e' j) :
    H.frozenField i b e = H.frozenField i b e' := by
  unfold frozenField
  congr 1
  apply H.agrees_before
  intro j hj
  by_cases hji : j = i
  · subst j
    simp [forceSign]
  · have hj' : j.val < i.val := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj)
      (fun h => hji (Fin.ext h))
    simpa only [forceSign, Function.update_of_ne hji] using he j hj'

theorem frozenField_measurable
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (i : Fin n) (b : Bool) :
    Measurable (fun p : (Signs n × Ω) × SpaceTime => H.frozenField i b p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hM : Measurable (fun p : Signs n × (Ω × SpaceTime) =>
      H.frozenField i b p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    measurable_from_prod_countable_right (fun e =>
      (H.state (forceSign e i b) (i.val+1)).field_predictable.mono F.predictable_le le_rfl)
  exact hM.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))

/-- The mass is read on the original base and sign product, before
passing to its completion. -/
noncomputable def frozenMass
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (i : Fin n) (p : Signs n × Ω) (r : ℝ) : ℝ :=
  ∫ x, H.frozenField i true p.1 p.2 r x - H.frozenField i false p.1 p.2 r x

theorem frozenMass_measurable
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (i : Fin n) : Measurable (fun p : (Signs n × Ω) × ℝ => H.frozenMass i p.1 p.2) := by
  have hM := (H.frozenField_measurable i true).sub (H.frozenField_measurable i false)
  have hPair : Measurable (fun p : ((Signs n × Ω) × ℝ) × ℝ =>
      H.frozenField i true p.1.1.1 p.1.1.2 p.1.2 p.2 -
        H.frozenField i false p.1.1.1 p.1.1.2 p.1.2 p.2) :=
    hM.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact hPair.stronglyMeasurable.integral_prod_right'.measurable

theorem frozenMass_eq_of_prefix
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (i : Fin n) {e e' : Signs n} (he : ∀ j : Fin n, j.val < i.val → e j = e' j)
    (ω : Ω) (r : ℝ) : H.frozenMass i (e,ω) r = H.frozenMass i (e',ω) r := by
  simp only [frozenMass, H.frozenField_eq_of_prefix i true he, H.frozenField_eq_of_prefix i false he]

theorem frozenField_ae_spatial_readout
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (i : Fin n) (b : Bool) {d' : BoundedPredictableField (F.withAuxiliary (fairSigns n))}
    (V : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d')
    {r : ℝ} (hF : ∀ x, ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      V.field z r x = H.frozenField i b z.2 z.1 r x) :
    ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n), ∀ᵐ x ∂volume, V.field z r x = H.frozenField i b z.2 z.1 r x := by
  have hBase := measurePreserving_auxiliary_signFirst (P := P) (n := n)
  have hArg : Measurable (fun p : AuxiliarySample P (fairSigns n) × ℝ => ((p.1.2,p.1.1),(r,p.2))) :=
    (hBase.measurable.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  have hRaw := (H.frozenField_measurable i b).comp hArg
  have hArg' : Measurable (fun p : AuxiliarySample P (fairSigns n) × ℝ => (p.1,(r,p.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hV := (V.field_predictable.mono (F.withAuxiliary (fairSigns n)).predictable_le le_rfl).comp hArg'
  have hMeas : MeasurableSet {p : AuxiliarySample P (fairSigns n) × ℝ |
      V.field p.1 r p.2 = H.frozenField i b p.1.2 p.1.1 r p.2} :=
    measurableSet_eq_fun hV hRaw
  exact (Measure.ae_ae_comm (μ := auxiliaryMeasure P (fairSigns n)) (ν := volume) hMeas).2
    (ae_of_all _ hF)

theorem frozenMass_ae_readout
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (i : Fin n) {d' : BoundedPredictableField (F.withAuxiliary (fairSigns n))}
    (VPlus VMinus : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d') {r : ℝ}
    (hP : ∀ x, ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      VPlus.field z r x = H.frozenField i true z.2 z.1 r x)
    (hM : ∀ x, ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      VMinus.field z r x = H.frozenField i false z.2 z.1 r x) :
    ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      H.frozenMass i (z.2,z.1) r = ∫ x, VPlus.field z r x - VMinus.field z r x := by
  filter_upwards [H.frozenField_ae_spatial_readout i true VPlus hP,
    H.frozenField_ae_spatial_readout i false VMinus hM] with z hp hm
  exact integral_congr_ae (by filter_upwards [hp,hm] with x hxp hxm; rw [hxp,hxm])

end SBM.RegularizedFiniteReplayHistory
