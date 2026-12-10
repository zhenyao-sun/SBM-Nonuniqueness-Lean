import SBM.CanonicalSelectedSourceLaw
import SBM.CanonicalSelectedStoppedOccupation
import SBM.StoppedSourceDensityCancellation

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
open SBM.SelectionSignProjection SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {W : WhiteNoise F} {μ : Measure Base} [IsProbabilityMeasure μ]
variable {η m D : ℝ} {u : Field Ω} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

set_option maxHeartbeats 1900000 in
/-- The actual single-slot likelihood cancels the stopped source's
denominator inside the selected expected source mass. -/
theorem RegularizedCanonicalSlotAlignment.selected_source_integral_cancel
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (hm : 0 < m) (hD : 0 < D) (i : ℕ) (b : Bool)
    (hA : MeasurableSet[F.filtration (sourceGridClock m i)] (A i))
    (hX : Measurable[F.filtration (sourceGridClock m i)] (X i))
    (hw : Measurable w) (hunit : (∫ y, w y ^ 2) = 1)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2)) :
    let s := sourceGridClock m i
    let ν := volume.restrict (Ioc s (s + m))
    let R := regularizedDriftSource η (J.referenceControl i b) u
    let β := J.occupation i
    let τ (ω : Ω) := sourceStopTime m s D (fun t => J.coordinate i t ω) (β ω)
    Integrable (fun z : Ω × ℝ => ∫ x, R z.1 z.2 x) (P.prod ν) →
    Integrable (Function.uncurry β) (P.prod ν) →
    (∫ ω in A i, (∫ r in s..s + m, ∫ x, R ω r x) ∂likelihoodMeasure P (J.likelihood i b)) =
      (signValue b * (tilt D / Real.sqrt m)) *
        ∫ ω in A i, (∫ r in s..s + m, stoppedRate β τ ω r) ∂P := by
  intro s ν R β τ hRI hβI
  have hClock (j : ℕ) : 0 ≤ sourceGridClock m j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact add_nonneg ih hm.le
  have hs : 0 ≤ s := hClock i
  have hst : s ≤ s + m := le_add_of_nonneg_right hm.le
  let L := J.likelihood i b
  let Q := likelihoodMeasure P L
  let δ := signValue b * (tilt D / Real.sqrt m)
  let E := A i
  let q (ω : Ω) := E.indicator (fun _ => (1 : ℝ)) ω
  let rate (r : ℝ) (ω : Ω) := ∫ x, R ω r x
  let ref (r : ℝ) (ω : Ω) := E.indicator (fun a => δ * stoppedRate β τ a r) ω
  have hE : MeasurableSet E := F.filtration.le s _ hA
  have hq : Measurable[F.filtration s] q := measurable_const.indicator hA
  have hL : Measurable L := (J.likelihood_measurable i b).mono (F.filtration.le _) le_rfl
  have hLb : ∀ᵐ ω ∂P, ‖L ω‖ ≤ 3 / 2 := by
    filter_upwards [J.likelihood_bound i b] with ω hω
    rw [Real.norm_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hω.1)]
    exact hω.2
  have hLi : Integrable L P := (integrable_const _).mono' hL.aestronglyMeasurable hLb
  have hτm : Measurable τ := (J.stop_time i).measurable.mono (J.stop_time i).measurableSpace_le le_rfl
  have hRP := predictable_regularizedDriftSource η _ _
    (J.referenceControl_predictable hm i b hA hX hw hunit) hu
  have hrm (r : ℝ) (hr : r ∈ Ioc s (s + m)) : Measurable[F.filtration r] (rate r) := by
    simpa only [rate, one_mul] using
      F.measurable_testedSource (hs.trans hr.1.le) R hRP (φ := fun _ => 1) measurable_const
  have hJoint : Integrable (fun z : ℝ × Ω => q z.2 * rate z.1 z.2 * L z.2) (ν.prod P) := by
    have hi : Integrable (fun z : ℝ × Ω => rate z.1 z.2) (ν.prod P) := hRI.swap
    have hqm : Measurable (fun z : ℝ × Ω => q z.2) := (hq.mono (F.filtration.le s) le_rfl).comp measurable_snd
    have hLm : Measurable (fun z : ℝ × Ω => L z.2) := hL.comp measurable_snd
    refine (hi.abs.mul_const (3 / 2)).mono'
      ((hqm.aestronglyMeasurable.mul hi.aestronglyMeasurable).mul hLm.aestronglyMeasurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hLb] with z h
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hq₁ : |q z.2| ≤ 1 := by
      by_cases h : z.2 ∈ E <;> simp [q, h]
    have h' : |L z.2| ≤ 3 / 2 := h
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hq₁) h'
      (abs_nonneg _) (abs_nonneg _)
  have hStop := stoppedRate_integrable hτm hβI
  have hRef : Integrable (fun z : ℝ × Ω => q z.2 * ref z.1 z.2) (ν.prod P) := by
    have hi := hStop.swap.const_mul δ
    have hS : MeasurableSet {z : ℝ × Ω | z.2 ∈ E} := measurable_snd hE
    refine (hi.indicator hS).congr (ae_of_all _ fun z => ?_)
    by_cases h : z.2 ∈ E <;> simp [ref, q, h, Function.uncurry]
  have hCancel (r : ℝ) (hr : r ∈ Ioc s (s + m)) :
      (fun ω => P[L | F.filtration r] ω * rate r ω) =ᵐ[P] ref r := by
    have hc (e : Bool) (t : ℝ) (ht : t ≤ s + m) :
        P[J.likelihood i e | F.filtration t] =ᵐ[P] fun ω => if ω ∈ E then
          denominator (signValue e) (tilt D) (Real.sqrt m) (J.coordinate i (min t (τ ω)) ω) else 1 := by
      cases e <;> simpa only [signValue, Bool.false_eq_true, if_false, if_true] using
        J.running_likelihood i _ t ht
    have hp := stoppedSource_conditionalDensity_mul (η := η) hm hD E (J.coordinate i) β
      (fun ω => sourceBump m (X i ω) w) u
      (fun ω => (J.coordinate_continuous i ω).continuousOn) (J.coordinate_initial i)
      (J.occupation_integrable i) (J.likelihood i) hc b hr
    filter_upwards [hp, J.occupation_formula i] with ω hp hβ
    change P[L | F.filtration r] ω * (∫ x, R ω r x) = ref r ω
    rw [← integral_const_mul]
    by_cases hE : ω ∈ E
    · rw [show ref r ω = δ * stoppedRate β τ ω r from indicator_of_mem hE _]
      by_cases hrτ : r ≤ τ ω
      · have hβr := hβ r
        change β ω r = _ at hβr
        rw [stoppedRate, if_pos hrτ, hβr, ← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change P[L | F.filtration r] ω * R ω r y =
            δ * (sourceBump m (X i ω) w y * regularizedCoeff η (u ω r y))
          rw [show P[L | F.filtration r] ω * R ω r y = _ from hp y,
            if_pos ⟨hE, hrτ⟩]
          unfold δ
          ring
      · rw [stoppedRate, if_neg hrτ, mul_zero, ← integral_zero (μ := volume) ℝ ℝ]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change P[L | F.filtration r] ω * R ω r y = 0
          rw [show P[L | F.filtration r] ω * R ω r y = _ from hp y,
            if_neg (fun h => hrτ h.2), mul_zero]
    · rw [show ref r ω = 0 from indicator_of_notMem hE _, ← integral_zero (μ := volume) ℝ ℝ]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change P[L | F.filtration r] ω * R ω r y = 0
        rw [show P[L | F.filtration r] ω * R ω r y = _ from hp y,
          if_neg (fun h => hE h.1), mul_zero]
  have h := integral_stoppedSource_density_cancel hst hLi hq rate ref hrm hJoint hRef hCancel
  have hLeft : (∫ ω in E, (∫ r in s..s + m, rate r ω) ∂Q) =
      ∫ ω, q ω * (∫ r in s..s + m, rate r ω) * L ω ∂P := by
    rw [show Q.restrict E = (P.restrict E).withDensity (fun ω => ENNReal.ofReal (L ω)) from
      restrict_withDensity hE _,
      integral_withDensity_eq_integral_toReal_smul hL.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    rw [← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [J.likelihood_bound i b] with ω hω
    have hω₀ := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hω.1
    change 0 ≤ L ω at hω₀
    by_cases hw : ω ∈ E
    · simp only [q, indicator_of_mem hw, ENNReal.toReal_ofReal hω₀, smul_eq_mul, one_mul, mul_comm]
    · simp only [q, indicator_of_notMem hw, zero_mul]
  have hRight : (∫ ω, q ω * (∫ r in s..s + m, ref r ω) ∂P) =
      δ * ∫ ω in E, (∫ r in s..s + m, stoppedRate β τ ω r) ∂P := by
    rw [← integral_const_mul, ← integral_indicator hE]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by
      by_cases hω : ω ∈ E
      · simp only [q, ref, indicator_of_mem hω, one_mul, intervalIntegral.integral_const_mul]
      · simp only [q, indicator_of_notMem hω, zero_mul]
  exact hLeft.trans (h.trans hRight)

end SBM
