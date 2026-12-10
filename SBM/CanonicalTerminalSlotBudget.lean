import SBM.CanonicalFixedSignSource
import SBM.CanonicalReferenceSourceBudget

open MeasureTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignedSourceMass
open scoped ENNReal

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {W : WhiteNoise F} {μ : Measure Base} [IsProbabilityMeasure μ]
variable {η m D : ℝ} {u : Field Ω} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

set_option maxHeartbeats 1500000 in
/-- The actual fixed-sign replay inherits the signed reference
partial-slot mass bound under the canonical base law. -/
theorem RegularizedCanonicalSlotAlignment.terminal_slot_signed_mass_le
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (hm : 0 < m) (hD : 0 < D) (i : Fin n) (e : Signs n)
    (hA : ∀ j, MeasurableSet[F.filtration (sourceGridClock m j)] (A j))
    (hX : ∀ j, Measurable[F.filtration (sourceGridClock m j)] (X j))
    (hw : Measurable w) (hw₀ : ∀ y, 0 ≤ w y) (hunit : (∫ y, w y ^ 2) = 1)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {G : StochasticBasis Base μ}
    (hField : ∀ e, Measurable[G.predictable] (fun z : Base × SpaceTime => field e z.1 z.2.1 z.2.2))
    (hControl : ∀ e, Measurable[G.predictable] (fun z : Base × SpaceTime => control e z.1 z.2.1 z.2.2))
    {t : ℝ} (ht : t ∈ Icc (sourceGridClock m i) (sourceGridClock m i + m)) :
    let s := sourceGridClock m i
    let Y (ω : Base) := ∫ r in s..t, ∫ x, regularizedDriftSource η (control e) (field e) ω r x
    ∀ᵐ ω ∂μ, signValue (e i) * Y ω ∈ Icc 0 m := by
  intro s Y
  let Q := likelihoodMeasure P (chronologicalDensity (fun j => J.likelihood j (extendSigns e j)) n)
  let L (ω : Ω) := ∫ r in s..t, ∫ x, regularizedDriftSource η (J.referenceControl i (e i)) u ω r x
  have hs : 0 ≤ s := by
    dsimp [s]
    induction i.val with
    | zero => exact le_rfl
    | succ k ih => exact add_nonneg ih hm.le
  have hY : Measurable Y := by
    have h := (G.measurable_testedSourcePrimitive (hs.trans ht.1) ht.1 _
      (predictable_regularizedDriftSource η _ _ (hControl e) (hField e)) (φ := fun _ => 1)
        measurable_const).mono (G.filtration.le t) le_rfl
    simpa only [one_mul] using h
  have hRef : ∀ᵐ ω ∂Q, signValue (e i) * L ω ∈ Icc 0 m :=
    (withDensity_absolutelyContinuous _ _).ae_le
      ((J.reference_slot_source_budget hm hD i (e i) hw₀).mono fun _ h => h t ht)
  have hEq : (fun ω => Y (J.liftSample e ω)) =ᵐ[Q] L := by
    simpa only [one_mul] using J.fixed_sign_slot_source_ae_eq hm i e hA hX hw hunit
      hu hField hControl ht (fun _ => 1)
  have hPre : ∀ᵐ ω ∂Q, signValue (e i) * Y (J.liftSample e ω) ∈ Icc 0 m := by
    filter_upwards [hEq,hRef] with ω hw hr
    rw [hw]
    exact hr
  have hM := (J.measurePreserving e)
  have hB : MeasurableSet {ω : Base | signValue (e i) * Y ω ∈ Icc 0 m} :=
    hY.const_mul (signValue (e i)) measurableSet_Icc
  rw [← hM.map_eq]
  exact (ae_map_iff hM.measurable.aemeasurable hB).2 hPre

end SBM
