import SBM.ReferenceGridSignExperiment
import SBM.ChronologicalForcedSignLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical
open SBM.SelectionSignProjection SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

/-- The actual fixed-sign canonical replay and its reference likelihood
realization, retaining the local reference coordinate and the matching
proposal, stopped control, and observed field. -/
structure RegularizedCanonicalSlotAlignment (W : WhiteNoise F) (μ : Measure Base)
    (η m D : ℝ) (u : Field Ω) (w : ℝ → ℝ) (n : ℕ)
    (A : ℕ → Set Ω) (X : ℕ → Ω → ℝ)
    (select : Signs n → Fin n → Set Base) (center : Signs n → Fin n → Base → ℝ)
    (field control : Signs n → Field Base) where
  likelihood : ℕ → Bool → Ω → ℝ
  liftSample : Signs n → Ω → Base
  coordinate : ℕ → ℝ → Ω → ℝ
  occupation : ℕ → Ω → ℝ → ℝ
  likelihood_measurable : ∀ i e, Measurable[F.filtration (sourceGridClock m (i + 1))] (likelihood i e)
  likelihood_bound : ∀ i e, ∀ᵐ ω ∂P, likelihood i e ω ∈ Icc (1 / 2 : ℝ) (3 / 2)
  likelihood_start : ∀ i e, P[likelihood i e | F.filtration (sourceGridClock m i)] =ᵐ[P] 1
  likelihood_sum : ∀ i, ∀ᵐ ω ∂P, likelihood i true ω + likelihood i false ω = 2
  measurePreserving : ∀ e, MeasurePreserving (liftSample e)
    (likelihoodMeasure P (chronologicalDensity (fun j => likelihood j (extendSigns e j)) n)) μ
  selection_matches : ∀ e i, (liftSample e ⁻¹' select e i : Set Ω) =ᵐ[
    likelihoodMeasure P (chronologicalDensity (fun j => likelihood j (extendSigns e j)) n)] A i
  center_matches : ∀ e i, center e i ∘ liftSample e =ᵐ[
    likelihoodMeasure P (chronologicalDensity (fun j => likelihood j (extendSigns e j)) n)] X i
  field_matches : ∀ e, ∀ t > 0, ∀ x, (fun ω => field e (liftSample e ω) t x) =ᵐ[
    likelihoodMeasure P (chronologicalDensity (fun j => likelihood j (extendSigns e j)) n)]
      fun ω => u ω t x
  control_matches : ∀ e, ∀ᵐ ω ∂likelihoodMeasure P
      (chronologicalDensity (fun j => likelihood j (extendSigns e j)) n),
    ∀ r x, control e (liftSample e ω) r x =
      chronologicalFieldSum (fun i => selectedReplayControl (A i) (sourceGridClock m i) m
        (signValue (extendSigns e i) * tilt D / Real.sqrt m) (fun ω' => sourceBump m (X i ω') w)
        (coordinate i) (fun ω' => sourceStopTime m (sourceGridClock m i) D
          (fun t => coordinate i t ω') (occupation i ω'))) n ω r x
  occupation_formula : ∀ i, ∀ᵐ ω ∂P, ∀ r, occupation i ω r =
    ∫ y, sourceBump m (X i ω) w y * regularizedCoeff η (u ω r y)
  occupation_integrable : ∀ i ω, IntervalIntegrable (occupation i ω) volume
    (sourceGridClock m i) (sourceGridClock m (i + 1))
  coordinate_continuous : ∀ i ω, Continuous (fun t => coordinate i t ω)
  coordinate_adapted : ∀ i t, t ≥ 0 → Measurable[F.filtration t] (coordinate i t)
  coordinate_initial : ∀ i, coordinate i (sourceGridClock m i) =ᵐ[P] 0
  coordinate_increment : ∀ i s, s ∈ Icc (sourceGridClock m i) (sourceGridClock m (i + 1)) →
    ∀ t ∈ Icc (sourceGridClock m i) (sourceGridClock m (i + 1)), s ≤ t →
      HasLaw (coordinate i t - coordinate i s) (gaussianReal 0 (t - s).toNNReal) P ∧
      Indep ((borel ℝ).comap (coordinate i t - coordinate i s)) (F.filtration s) P
  stop_time : ∀ i, IsStoppingTime F.filtration (fun ω =>
    sourceStopTime m (sourceGridClock m i) D (fun t => coordinate i t ω) (occupation i ω))
  running_likelihood : ∀ i e r, r ≤ sourceGridClock m (i + 1) →
    P[likelihood i e | F.filtration r] =ᵐ[P] fun ω => if ω ∈ A i then
      denominator (if e then 1 else -1) (tilt D) (Real.sqrt m)
        (coordinate i (min r (sourceStopTime m (sourceGridClock m i) D
          (fun t => coordinate i t ω) (occupation i ω))) ω) else 1

end SBM
