import SBM.FrozenForcedSelection
import SBM.CanonicalForcedPrefixMoment

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionInitialScreens
open SBM.SelectionScreenInitialEnvelope SBM.SelectionPacking

namespace SBM

/-- A measure-preserving observation preserves the conditional law
on the preimage of a measurable event. -/
theorem measurePreserving_cond_preimage {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {Q : Measure Ξ}
    {f : Ω → Ξ} (hf : MeasurePreserving f P Q) {E : Set Ξ} (hE : MeasurableSet E) :
    MeasurePreserving f P[|f ⁻¹' E] Q[|E] := by
  refine ⟨hf.measurable, ?_⟩
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul,
    hf.measure_preimage hE.nullMeasurableSet, ← Measure.restrict_map hf.measurable hE, hf.map_eq]

end SBM

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs n → RegularizedReplayState W η d}

set_option maxHeartbeats 1800000 in
/-- A frozen sign branch has the same terminal Gaussian prefix as
its actual terminal replay, at the selected center and freeze time. -/
theorem frozen_prefix_ae_eq_terminal
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    {d' : BoundedPredictableField (F.withAuxiliary (fairSigns n))}
    (V : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d')
    (i : Fin n) (b : Bool) (N : ℕ) (α : ℝ)
    (hField : ∀ t > 0, ∀ x, ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      V.field z t x = (H.state (forceSign (auxiliarySnd z) i b) (i.val + 1)).field (auxiliaryFst z) t x)
    {t : ℝ} (ht₀ : 0 < t) (ht : t ≤ sourceGridClock m (i.val + 1)) :
    let Q := auxiliaryMeasure P (fairSigns n)
    let Ω' := AuxiliarySample P (fairSigns n)
    let W (z : Ω') := (proposal i (H.state (auxiliarySnd z) i)).center (auxiliaryFst z)
    (fun z => prefixScreen N (fun j => fieldDyadicScreen α (W z) j (V.field z t))) =ᵐ[Q]
      fun z => prefixScreen N (fun j => fieldDyadicScreen α (W z) j
        ((U (forceSign (auxiliarySnd z) i b)).field (auxiliaryFst z) t)) := by
  intro Q Ω' Y
  let F' := F.withAuxiliary (fairSigns n)
  have hp (x : ℝ) : ∀ᵐ z ∂Q, V.field z t x =
      (U (forceSign (auxiliarySnd z) i b)).field (auxiliaryFst z) t x := by
    have hAll : ∀ᵐ ω ∂P, ∀ e, (H.state e (i.val + 1)).field ω t x = (U e).field ω t x :=
      ae_all_iff.2 fun e => H.field_ae_eq_through_terminal e i.isLt ht₀ ht x
    have hAll' := (measurePreserving_auxiliary_fst (P := P) (ν := fairSigns n)).quasiMeasurePreserving.ae hAll
    filter_upwards [hField t ht₀ x,hAll'] with z hz h
    exact hz.trans (h (forceSign (auxiliarySnd z) i b))
  have hV : Measurable (fun p : Ω' × ℝ => V.field p.1 t p.2) :=
    (V.field_predictable.mono F'.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hU : Measurable (fun p : Ω' × ℝ =>
      (U (forceSign (auxiliarySnd p.1) i b)).field (auxiliaryFst p.1) t p.2) := by
    have hS : Measurable (fun p : Ω' × ℝ => forceSign (auxiliarySnd p.1) i b) :=
      (measurable_of_countable (fun e : Signs n => forceSign e i b)).comp
        (measurePreserving_auxiliary_snd.measurable.comp measurable_fst)
    have hm : Measurable (fun p : Ω' × ℝ => ((auxiliaryFst p.1 : Ω),p.2)) :=
      (measurePreserving_auxiliary_fst.measurable.comp measurable_fst).prodMk measurable_snd
    have hF : Measurable (fun p : Signs n × (Ω × ℝ) => (U p.1).field p.2.1 t p.2.2) :=
      measurable_from_prod_countable_right fun e => ((U e).field_predictable.mono F.predictable_le le_rfl).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact hF.comp (hS.prodMk hm)
  have hM : MeasurableSet {p : Ω' × ℝ | V.field p.1 t p.2 =
      (U (forceSign (auxiliarySnd p.1) i b)).field (auxiliaryFst p.1) t p.2} := measurableSet_eq_fun hV hU
  have he := (Measure.ae_ae_comm (μ := Q) (ν := volume) hM).2 (ae_of_all _ hp)
  filter_upwards [he] with z hz
  congr 1
  funext j
  apply integral_congr_ae
  have hw' : ∀ᵐ x : ℝ, V.field z t x = (U (forceSign (auxiliarySnd z) i b)).field (auxiliaryFst z) t x := hz
  exact hw'.mono fun x hx => congrArg (gaussianTest α (dyadicRadius j) (Y z) x * ·) hx

end SBM.RegularizedFiniteReplayHistory
