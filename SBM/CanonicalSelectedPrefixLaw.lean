import SBM.CanonicalSelectedObservation
import SBM.RegularizedSelectedInitialScreen

open MeasureTheory Filter Set Finset
open scoped ENNReal
open SBM.SelectionSignProjection SBM.SelectionSignLaw
open SBM.SelectionInitialScreens SBM.SelectionPacking SBM.SelectionScreenInitialEnvelope

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {W : WhiteNoise F} {μ : Measure Base} [IsProbabilityMeasure μ]
variable {η m D : ℝ} {u : Field Ω} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

/-- The centered Gaussian prefix at a fixed observation time is a
measurable scalar readout of a measurable field slice and center. -/
theorem measurable_fieldDyadicPrefix {S : Type*} [MeasurableSpace S]
    (N : ℕ) (α : ℝ) {X : S → ℝ} (hX : Measurable X)
    {U : S → ℝ → ℝ} (hU : Measurable (Function.uncurry U)) :
    Measurable (fun ω => prefixScreen N (fun j => fieldDyadicScreen α (X ω) j (U ω))) := by
  have hm (j : ℕ) : Measurable (fun ω => fieldDyadicScreen α (X ω) j (U ω)) := by
    unfold fieldDyadicScreen gaussianTest
    have he := (measurable_snd.sub (hX.comp measurable_fst)).pow_const 2
    have hG := (((he.const_mul (-α)).div_const (dyadicRadius j)).exp).const_mul (dyadicRadius j)⁻¹
    exact (hG.mul hU).stronglyMeasurable.integral_prod_right'.measurable
  unfold prefixScreen
  refine Finset.measurable_range_sup'' (f := fun k ω =>
    (∑ j ∈ range (k + 1), fieldDyadicScreen α (X ω) j (U ω)) / ((k : ℝ) + 1)) fun k _ => ?_
  exact (Finset.measurable_fun_sum _ fun j _ => hm j).div_const _

/-- The actual lower or upper terminal prefix, evaluated around the
matched selected center, has the single-slot tilted reference law. -/
theorem RegularizedCanonicalSlotAlignment.forced_selected_prefix_law
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (i : Fin n) (b : Bool) (N : ℕ) (α : ℝ) {t : ℝ} (ht : 0 < t)
    (hSelect : ∀ e, MeasurableSet (select e i)) (hA : MeasurableSet (A i))
    (hCenter : ∀ e, Measurable (center e i)) (hX : Measurable (X i))
    (hU : Measurable (fun z : Ω × ℝ => u z.1 t z.2))
    (hField : ∀ e, Measurable (fun z : Base × ℝ => field e z.1 t z.2)) :
    let read (e : Signs n) (a : Base) :=
      prefixScreen N (fun j => fieldDyadicScreen α (center e i a) j (field e a t))
    let original (ω : Ω) := prefixScreen N (fun j => fieldDyadicScreen α (X i ω) j (u ω t))
    ((fairSigns n).prod μ).map
        (fun z => (select (forceSign z.1 i b) i).indicator (read (forceSign z.1 i b)) z.2) =
      (likelihoodMeasure P (J.likelihood i b)).map ((A i).indicator original) := by
  intro read original
  refine J.forced_selected_observation_law i b hSelect hA read
    (fun e => measurable_fieldDyadicPrefix N α (hCenter e) (hField e))
    original (measurable_fieldDyadicPrefix N α hX hU) ?_
  intro e _
  let Q := likelihoodMeasure P (chronologicalDensity (fun j => J.likelihood j (extendSigns e j)) n)
  have hDom : Q ≤ ENNReal.ofReal ((3 / 2 : ℝ) ^ n) • P := by
    apply likelihoodMeasure_le_smul
    exact (chronologicalDensity_mem_Icc _ (fun j => J.likelihood_bound j _) n).mono fun _ h => h.2
  letI : IsFiniteMeasure Q :=
    ⟨(hDom univ).trans_lt (by simp only [Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ENNReal.ofReal_lt_top])⟩
  have hL : Measurable (fun p : Ω × ℝ => field e (J.liftSample e p.1) t p.2) :=
    (hField e).comp (((J.measurePreserving e).measurable.comp measurable_fst).prodMk measurable_snd)
  have heM : MeasurableSet {z : Ω × ℝ | field e (J.liftSample e z.1) t z.2 = u z.1 t z.2} :=
    measurableSet_eq_fun hL hU
  have he : ∀ᵐ ω ∂Q, ∀ᵐ x ∂volume, field e (J.liftSample e ω) t x = u ω t x :=
    (Measure.ae_ae_comm heM).2 (ae_of_all _ fun x => J.field_matches e t ht x)
  filter_upwards [J.center_matches e i, he] with ω hc hu _
  change center e i (J.liftSample e ω) = X i ω at hc
  change prefixScreen N (fun j => fieldDyadicScreen α (center e i (J.liftSample e ω)) j
     (field e (J.liftSample e ω) t)) = _
  rw [hc]
  congr 1
  funext j
  apply integral_congr_ae
  exact hu.mono fun x hv => congrArg (gaussianTest α (dyadicRadius j) (X i ω) x * ·) hv

end SBM
