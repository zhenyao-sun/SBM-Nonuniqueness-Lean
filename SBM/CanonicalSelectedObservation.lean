import SBM.RegularizedCanonicalSlotAlignment

open MeasureTheory Filter Set
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {W : WhiteNoise F} {μ : Measure Base} [IsProbabilityMeasure μ]
variable {η m D : ℝ} {u : Field Ω} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

/-- Fixing the sign of the actual canonical replay gives the exact
selected scalar law from the corresponding single-slot reference tilt. -/
theorem RegularizedCanonicalSlotAlignment.forced_selected_observation_law
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (i : Fin n) (b : Bool)
    (hSelect : ∀ e, MeasurableSet (select e i)) (hA : MeasurableSet (A i))
    (read : Signs n → Base → ℝ) (hRead : ∀ e, Measurable (read e))
    (original : Ω → ℝ) (hOriginal : Measurable original)
    (hMatch : ∀ e, e i = b → ∀ᵐ ω ∂likelihoodMeasure P
        (chronologicalDensity (fun j => J.likelihood j (extendSigns e j)) n),
      ω ∈ A i → read e (J.liftSample e ω) = original ω) :
    ((fairSigns n).prod μ).map
        (fun z => (select (forceSign z.1 i b) i).indicator (read (forceSign z.1 i b)) z.2) =
      (likelihoodMeasure P (J.likelihood i b)).map ((A i).indicator original) := by
  let f (z : Signs n × Base) := (select z.1 i).indicator (read z.1) z.2
  have hf : Measurable f :=
    measurable_from_prod_countable_right fun e => (hRead e).indicator (hSelect e)
  apply forced_sign_replay_observation_law J.likelihood
    (fun j e => (J.likelihood_measurable j e).mono (F.filtration.le _) le_rfl)
    J.likelihood_bound J.likelihood_sum J.liftSample J.measurePreserving f hf
    ((A i).indicator original) (hOriginal.indicator hA) i b
  intro e he
  filter_upwards [J.selection_matches e i, hMatch e he] with ω hE hR
  change (J.liftSample e ω ∈ select e i) = (ω ∈ A i) at hE
  change (select e i).indicator (read e) (J.liftSample e ω) =
    (A i).indicator original ω
  by_cases h : ω ∈ A i
  · rw [indicator_of_mem h, indicator_of_mem (hE.symm ▸ h), hR h]
  · rw [indicator_of_notMem h, indicator_of_notMem (fun hs => h (hE ▸ hs))]

/-- The selected probability and selected integrals of matched
observations transfer with the same normalization. -/
theorem RegularizedCanonicalSlotAlignment.forced_selected_integral
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (i : Fin n) (b : Bool)
    (hSelect : ∀ e, MeasurableSet (select e i)) (hA : MeasurableSet (A i))
    (read : Signs n → Base → ℝ) (hRead : ∀ e, Measurable (read e))
    (original : Ω → ℝ) (hOriginal : Measurable original)
    (hMatch : ∀ e, e i = b → ∀ᵐ ω ∂likelihoodMeasure P
        (chronologicalDensity (fun j => J.likelihood j (extendSigns e j)) n),
      ω ∈ A i → read e (J.liftSample e ω) = original ω) :
    let gate := {z : Signs n × Base | z.2 ∈ select (forceSign z.1 i b) i}
    (∫ z in gate, read (forceSign z.1 i b) z.2 ∂(fairSigns n).prod μ) =
      ∫ ω in A i, original ω ∂likelihoodMeasure P (J.likelihood i b) := by
  intro gate
  let ν := (fairSigns n).prod μ
  let Q := likelihoodMeasure P (J.likelihood i b)
  let f (z : Signs n × Base) := (select (forceSign z.1 i b) i).indicator
    (read (forceSign z.1 i b)) z.2
  have hf : Measurable f := measurable_from_prod_countable_right fun e =>
    (hRead (forceSign e i b)).indicator (hSelect (forceSign e i b))
  have hg : MeasurableSet gate := by
    have he : gate = ⋃ e : Signs n, ({e} : Set (Signs n)) ×ˢ select (forceSign e i b) i := by
      ext z
      simp [gate, mem_prod]
    rw [he]
    exact MeasurableSet.iUnion fun e => (measurableSet_singleton e).prod (hSelect (forceSign e i b))
  have hLaw := J.forced_selected_observation_law i b hSelect hA read hRead original hOriginal hMatch
  calc
    _ = ∫ z, f z ∂ν := by
      rw [← integral_indicator hg]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by by_cases h : z.2 ∈ select (forceSign z.1 i b) i <;> simp [f, gate, h]
    _ = ∫ y : ℝ, y ∂ν.map f :=
      (integral_map hf.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm
    _ = ∫ ω, (A i).indicator original ω ∂Q := by
      rw [show ν.map f = Q.map ((A i).indicator original) from hLaw]
      exact integral_map (hOriginal.indicator hA).aemeasurable stronglyMeasurable_id.aestronglyMeasurable
    _ = _ := integral_indicator hA

end SBM
