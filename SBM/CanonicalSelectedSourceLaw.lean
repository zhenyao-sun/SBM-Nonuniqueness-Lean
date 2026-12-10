import SBM.CanonicalSelectedObservation
import SBM.RegularizedSourceTransport
import SBM.TestedSourceHistory

open MeasureTheory Set Filter
open scoped Classical ENNReal
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {W : WhiteNoise F} {μ : Measure Base} [IsProbabilityMeasure μ]
variable {η m D : ℝ} {u : Field Ω} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

noncomputable abbrev RegularizedCanonicalSlotAlignment.referenceControl
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (i : ℕ) (e : Bool) : Field Ω :=
  selectedReplayControl (A i) (sourceGridClock m i) m
    (signValue e * tilt D / Real.sqrt m) (fun ω => sourceBump m (X i ω) w)
    (J.coordinate i) (fun ω => sourceStopTime m (sourceGridClock m i) D
      (fun t => J.coordinate i t ω) (J.occupation i ω))

/-- The reference controls in the alignment have the predictable
versions used in the common-noise source identities. -/
theorem RegularizedCanonicalSlotAlignment.referenceControl_predictable
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (hm : 0 < m) (i : ℕ) (e : Bool)
    (hA : MeasurableSet[F.filtration (sourceGridClock m i)] (A i))
    (hX : Measurable[F.filtration (sourceGridClock m i)] (X i))
    (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => J.referenceControl i e z.1 z.2.1 z.2.2) := by
  have hClock : ∀ i, 0 ≤ sourceGridClock m i := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact add_nonneg ih hm.le
  let s := sourceGridClock m i
  let g := PredictableL2.ofStartMeasurableBump (hClock i)
    (le_add_of_nonneg_right hm.le) hm hX hw hunit
  refine F.predictable_selectedReplayControl (hClock i) hA _ g rfl _ ?_
    (fun ω => (J.coordinate_continuous i ω).continuousOn) (J.stop_time i) ?_
  · intro t ht
    exact J.coordinate_adapted i t ((hClock i).trans ht.1)
  · intro ω
    exact (hClock i).trans
      (clampedFirstHit_spec (le_add_of_nonneg_right hm.le) (fun _ h => h.1)).1.1

set_option maxHeartbeats 2400000 in
/-- The selected, sign-forced source increment of the actual canonical
replay is exactly the reference increment under its single-slot tilt. -/
theorem RegularizedCanonicalSlotAlignment.forced_selected_source_integral
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (hm : 0 < m) (i : Fin n) (b : Bool)
    (hSelect : ∀ e, MeasurableSet (select e i))
    (hA : ∀ j, MeasurableSet[F.filtration (sourceGridClock m j)] (A j))
    (hX : ∀ j, Measurable[F.filtration (sourceGridClock m j)] (X j))
    (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {G : StochasticBasis Base μ}
    (hField : ∀ e, Measurable[G.predictable] (fun z : Base × SpaceTime => field e z.1 z.2.1 z.2.2))
    (hControl : ∀ e, Measurable[G.predictable] (fun z : Base × SpaceTime => control e z.1 z.2.1 z.2.2))
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    let s := sourceGridClock m i
    let t := s + m
    let gate := {z : Signs n × Base | z.2 ∈ select (forceSign z.1 i b) i}
    (∫ z in gate, (∫ r in s..t, ∫ x, φ x *
      regularizedDriftSource η (control (forceSign z.1 i b)) (field (forceSign z.1 i b)) z.2 r x)
        ∂(fairSigns n).prod μ) =
      ∫ ω in A i, (∫ r in s..t, ∫ x, φ x * regularizedDriftSource η (J.referenceControl i b) u ω r x)
        ∂likelihoodMeasure P (J.likelihood i b) := by
  intro s t gate
  let B (e : Signs n) := chronologicalFieldSum (fun j => J.referenceControl j (extendSigns e j)) n
  let S (e : Signs n) := regularizedDriftSource η (control e) (field e)
  let R := regularizedDriftSource η (J.referenceControl i b) u
  have hc : Monotone (sourceGridClock m) :=
    monotone_nat_of_le_succ fun j => le_add_of_nonneg_right hm.le
  have hs : 0 ≤ s := hc (Nat.zero_le i.val)
  have hst : s ≤ t := le_add_of_nonneg_right hm.le
  have hBc (j : ℕ) (a : Bool) := J.referenceControl_predictable hm j a (hA j) (hX j) hw hunit
  have hR := predictable_regularizedDriftSource η (J.referenceControl i b) u (hBc i b) hu
  have hS (e : Signs n) := predictable_regularizedDriftSource η (control e) (field e) (hControl e) (hField e)
  let read (e : Signs n) (z : Base) := ∫ r in s..t, ∫ x, φ x * S e z r x
  let original (ω : Ω) := ∫ r in s..t, ∫ x, φ x * R ω r x
  refine J.forced_selected_integral i b hSelect (F.filtration.le _ _ (hA i))
    read (fun e => (G.measurable_testedSourcePrimitive (hs.trans hst) hst _
      (hS e) hφ).mono (G.filtration.le _) le_rfl)
    original ((F.measurable_testedSourcePrimitive (hs.trans hst) hst _
      hR hφ).mono (F.filtration.le _) le_rfl) ?_
  intro e he
  let Q := likelihoodMeasure P (chronologicalDensity (fun j => J.likelihood j (extendSigns e j)) n)
  have hDom : Q ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ n) • P := by
    apply likelihoodMeasure_le_smul
    exact (chronologicalDensity_mem_Icc _ (fun j => J.likelihood_bound j _) n).mono fun _ h => h.2
  letI : IsFiniteMeasure Q :=
    ⟨(hDom univ).trans_lt (by simp only [Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ENNReal.ofReal_lt_top])⟩
  have hpull : Measurable (fun z : Ω × SpaceTime => (J.liftSample e z.1, z.2)) :=
    ((J.measurePreserving e).measurable.comp measurable_fst).prodMk measurable_snd
  have hSource := regularizedSource_ae_of_pointwise (P := Q) η
    (control e ∘ J.liftSample e) (B e) (field e ∘ J.liftSample e) u
    (((hControl e).mono G.predictable_le le_rfl).comp hpull)
    (Finset.measurable_sum _ fun j _ => (hBc j _).mono F.predictable_le le_rfl)
    (((hField e).mono G.predictable_le le_rfl).comp hpull)
    (hu.mono F.predictable_le le_rfl) (J.control_matches e) (J.field_matches e)
  have hEq := testedSourcePrimitive_ae_of_product (P := Q) hs hst
    (S e ∘ J.liftSample e) (regularizedDriftSource η (B e) u) hSource φ
  filter_upwards [hEq] with ω hω _
  change read e (J.liftSample e ω) = _ at hω
  rw [hω]
  unfold original
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc s t) measurableSet_Ioc] with r hr
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    have hslot : r ∈ Ioc (sourceGridClock m i) (sourceGridClock m (i.val + 1)) := hr
    have hlocal := chronological_sum_on_slot (sourceGridClock m) hc
      (fun j => J.referenceControl j (extendSigns e j) ω r x) n
      (fun j _ hj => by
        apply if_neg
        exact fun h => hj h.2.1) i.isLt hslot
    have hsign : extendSigns e i = b := by simp [extendSigns, i.isLt, he]
    change φ x * (B e ω r x * regularizedCoeff η (u ω r x)) =
      φ x * (J.referenceControl i b ω r x * regularizedCoeff η (u ω r x))
    rw [show B e ω r x = _ from hlocal]
    change φ x * (J.referenceControl i (extendSigns e i) ω r x * _) = _
    rw [hsign]

end SBM
