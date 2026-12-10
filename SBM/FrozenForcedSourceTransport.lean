import SBM.RegularizedFrozenForcedPair
import SBM.RegularizedReplaySlotSupport
import SBM.RegularizedSourceTransport

open MeasureTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

/-- Field identities at each deterministic time and space point
preserve the tested primitive on a finite slab. -/
theorem testedSourcePrimitive_ae_of_fixed_sites {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {s t : ℝ} (hst : s ≤ t)
    (u v : Field Ω)
    (hu : Measurable (fun p : Ω × SpaceTime => u p.1 p.2.1 p.2.2))
    (hv : Measurable (fun p : Ω × SpaceTime => v p.1 p.2.1 p.2.2))
    (he : ∀ r ∈ Ioc s t, ∀ x, (fun ω => u ω r x) =ᵐ[P] fun ω => v ω r x)
    (φ : ℝ → ℝ) :
    (fun ω => ∫ r in s..t, ∫ x, φ x * u ω r x) =ᵐ[P]
      fun ω => ∫ r in s..t, ∫ x, φ x * v ω r x := by
  let Λ := (volume.restrict (Ioc s t)).prod (volume : Measure ℝ)
  have hM : MeasurableSet {p : Ω × SpaceTime | u p.1 p.2.1 p.2.2 = v p.1 p.2.1 p.2.2} :=
    measurableSet_eq_fun hu hv
  have hSites : ∀ᵐ p ∂Λ, ∀ᵐ ω ∂P, u ω p.1 p.2 = v ω p.1 p.2 :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod MeasurableSet.univ)).2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr => ae_of_all _ fun _ => ⟨hr,mem_univ _⟩) |>.mono
        fun p hp => he p.1 hp.1 p.2
  have h := (Measure.ae_ae_comm hM).2 hSites
  filter_upwards [h] with ω hw
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := volume.restrict (Ioc s t)) (ν := volume) hw] with r hr
  exact integral_congr_ae (hr.mono fun x hx => congrArg (φ x * ·) hx)

end SBM

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {d : BoundedPredictableField F} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {proposal : ∀ i, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m i) RX}
variable {U : Signs n → RegularizedReplayState W η d}

set_option maxHeartbeats 1900000 in
/-- A frozen forced prefix has the exact signed branch source
increment on the construction slot, before the freeze. -/
theorem frozen_source_primitive_eq_terminal
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    {d' : BoundedPredictableField (F.withAuxiliary (fairSigns n))}
    (V : RegularizedReplayState (W.withAuxiliary (fairSigns n)) η d')
    (i : Fin n) (b : Bool)
    (hField : ∀ t > 0, ∀ x, ∀ᵐ z ∂auxiliaryMeasure P (fairSigns n),
      V.field z t x = (H.state (forceSign (auxiliarySnd z) i b) (i.val + 1)).field (auxiliaryFst z) t x)
    (hControl : ∀ z t x, 0 < t →
      V.control z t x = (H.state (forceSign (auxiliarySnd z) i b) (i.val + 1)).control (auxiliaryFst z) t x)
    {t : ℝ} (ht : t ∈ Icc (sourceGridClock m i) (sourceGridClock m (i.val + 1)))
    (φ : ℝ → ℝ) :
    let Q := auxiliaryMeasure P (fairSigns n)
    let s := sourceGridClock m i
    (fun z => ∫ r in s..t, ∫ x, φ x * V.source z r x) =ᵐ[Q]
    fun z => ∫ r in s..t, ∫ x, φ x * (U (forceSign (auxiliarySnd z) i b)).source (auxiliaryFst z) r x := by
  intro Q s
  let F' := F.withAuxiliary (fairSigns n)
  let Ω' := AuxiliarySample P (fairSigns n)
  let S : Field Ω' := fun z r x => (U (forceSign (auxiliarySnd z) i b)).source (auxiliaryFst z) r x
  have hV : Measurable (fun p : Ω' × SpaceTime => V.source p.1 p.2.1 p.2.2) :=
    (predictable_regularizedDriftSource η _ _ V.control_predictable V.field_predictable).mono
      F'.predictable_le le_rfl
  have hS : Measurable (fun p : Ω' × SpaceTime => S p.1 p.2.1 p.2.2) := by
    have hmF : Measurable (fun p : Ω' × SpaceTime => forceSign (auxiliarySnd p.1) i b) :=
      (measurable_of_countable (fun e : Signs n => forceSign e i b)).comp
        (measurePreserving_auxiliary_snd.measurable.comp measurable_fst)
    have hmA : Measurable (fun p : Ω' × SpaceTime => ((auxiliaryFst p.1 : Ω),p.2)) :=
      (measurePreserving_auxiliary_fst.measurable.comp measurable_fst).prodMk measurable_snd
    have hm : Measurable (fun p : Signs n × (Ω × SpaceTime) => (U p.1).source p.2.1 p.2.2.1 p.2.2.2) :=
      measurable_from_prod_countable_right fun e =>
        (predictable_regularizedDriftSource η _ _ (U e).control_predictable (U e).field_predictable).mono
          F.predictable_le le_rfl
    exact hm.comp (hmF.prodMk hmA)
  apply testedSourcePrimitive_ae_of_fixed_sites ht.1 V.source S hV hS _ φ
  intro r hr x
  have hs : 0 ≤ s := by
    dsimp [s]
    induction i.val with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg ih hm.le
  have hr₀ : 0 < r := hs.trans_lt hr.1
  have hCut := hr.2.trans ht.2
  have hAll : ∀ᵐ ω ∂P, ∀ e, (H.state e (i.val + 1)).field ω r x = (U e).field ω r x :=
    ae_all_iff.2 fun e => H.field_ae_eq_through_terminal e i.isLt hr₀ hCut x
  have hAll' := (measurePreserving_auxiliary_fst (P := P) (ν := fairSigns n)).quasiMeasurePreserving.ae hAll
  filter_upwards [hField r hr₀ x, hAll'] with z hz hw
  let e := forceSign (auxiliarySnd z) i b
  have hc : (H.state e (i.val + 1)).control (auxiliaryFst z) r x = (U e).control (auxiliaryFst z) r x := by
    rw [← H.terminal e]
    exact (H.control_eq_through_prefix e i.isLt le_rfl _ hCut x).symm
  have hCv := (hControl z r x hr₀).trans hc
  have hFv := hz.trans (hw e)
  change V.control z r x * regularizedCoeff η (V.field z r x) =
    (U e).control (auxiliaryFst z) r x * regularizedCoeff η ((U e).field (auxiliaryFst z) r x)
  rw [hCv,hFv]

end SBM.RegularizedFiniteReplayHistory
