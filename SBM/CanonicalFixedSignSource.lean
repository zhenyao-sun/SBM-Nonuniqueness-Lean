import SBM.CanonicalSelectedSourceLaw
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

set_option maxHeartbeats 2300000 in
/-- Each fixed-sign terminal replay has exactly its reference source
increment on every deterministic partial interval of the current slot. -/
theorem RegularizedCanonicalSlotAlignment.fixed_sign_slot_source_ae_eq
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (hm : 0 < m) (i : Fin n) (e : Signs n)
    (hA : ∀ j, MeasurableSet[F.filtration (sourceGridClock m j)] (A j))
    (hX : ∀ j, Measurable[F.filtration (sourceGridClock m j)] (X j))
    (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {G : StochasticBasis Base μ}
    (hField : ∀ e, Measurable[G.predictable] (fun z : Base × SpaceTime => field e z.1 z.2.1 z.2.2))
    (hControl : ∀ e, Measurable[G.predictable] (fun z : Base × SpaceTime => control e z.1 z.2.1 z.2.2))
    {t : ℝ} (ht : t ∈ Icc (sourceGridClock m i) (sourceGridClock m i + m))
    (φ : ℝ → ℝ) :
    let s := sourceGridClock m i
    (fun ω => ∫ r in s..t, ∫ x, φ x *
      regularizedDriftSource η (control e) (field e) (J.liftSample e ω) r x)
        =ᵐ[likelihoodMeasure P (chronologicalDensity (fun j => J.likelihood j (extendSigns e j)) n)]
    fun ω => ∫ r in s..t, ∫ x, φ x * regularizedDriftSource η (J.referenceControl i (e i)) u ω r x := by
  intro s
  let B (e : Signs n) := chronologicalFieldSum (fun j => J.referenceControl j (extendSigns e j)) n
  let S (e : Signs n) := regularizedDriftSource η (control e) (field e)
  have hc : Monotone (sourceGridClock m) :=
    monotone_nat_of_le_succ fun j => le_add_of_nonneg_right hm.le
  have hs : 0 ≤ s := hc (Nat.zero_le i.val)
  have hst : s ≤ t := ht.1
  have hBc (j : ℕ) (a : Bool) := J.referenceControl_predictable hm j a (hA j) (hX j) hw hunit
  let read (e : Signs n) (z : Base) := ∫ r in s..t, ∫ x, φ x * S e z r x
  let original (ω : Ω) := ∫ r in s..t, ∫ x, φ x *
    regularizedDriftSource η (J.referenceControl i (e i)) u ω r x
  change (fun ω => read e (J.liftSample e ω)) =ᵐ[_] original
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
  filter_upwards [hEq] with ω hω
  change read e (J.liftSample e ω) = _ at hω
  rw [hω]
  unfold original
  rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc s t) measurableSet_Ioc] with r hr
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    have hslot : r ∈ Ioc (sourceGridClock m i) (sourceGridClock m (i.val + 1)) :=
      ⟨hr.1, hr.2.trans ht.2⟩
    have hlocal := chronological_sum_on_slot (sourceGridClock m) hc
      (fun j => J.referenceControl j (extendSigns e j) ω r x) n
      (fun j _ hj => by
        apply if_neg
        exact fun h => hj h.2.1) i.isLt hslot
    have hsign : extendSigns e i = e i := by simp [extendSigns, i.isLt]
    change φ x * (B e ω r x * regularizedCoeff η (u ω r x)) =
      φ x * (J.referenceControl i (e i) ω r x * regularizedCoeff η (u ω r x))
    rw [show B e ω r x = _ from hlocal]
    change φ x * (J.referenceControl i (extendSigns e i) ω r x * _) = _
    rw [hsign]

end SBM
