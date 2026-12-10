import SBM.SourceLikelihoodMixture
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The local joint law of a fair sign and its conditionally tilted
sample. The true sign uses the plus likelihood. -/
noncomputable def sourceSignChoice (P : Measure Ω) (plus minus : Ω → ℝ) : Measure (Bool × Ω) :=
  (1 / 2 : ℝ≥0∞) • ((likelihoodMeasure P plus).map (fun ω => (true, ω)) +
    (likelihoodMeasure P minus).map (fun ω => (false, ω)))

/-- Under affine cancellation the unsigned sample has the original
law, including all its jointly measurable observables. -/
theorem sourceSignChoice_map_sample {plus minus V : Ω → ℝ} {a : ℝ}
    (hpm : Measurable plus) (hp₀ : ∀ᵐ ω ∂P, 0 ≤ plus ω) (hm₀ : ∀ᵐ ω ∂P, 0 ≤ minus ω)
    (hp : plus =ᵐ[P] fun ω => 1 + a * V ω)
    (hm : minus =ᵐ[P] fun ω => 1 - a * V ω) :
    (sourceSignChoice P plus minus).map Prod.snd = P := by
  have hPair (e : Bool) : Measurable (fun ω : Ω => (e, ω)) := by fun_prop
  rw [sourceSignChoice, Measure.map_smul, Measure.map_add _ _ measurable_snd,
    Measure.map_map measurable_snd (hPair true), Measure.map_map measurable_snd (hPair false)]
  change (1 / 2 : ℝ≥0∞) • ((likelihoodMeasure P plus).map id + (likelihoodMeasure P minus).map id) = P
  rw [Measure.map_id, Measure.map_id, likelihoodMeasure_opposite_affine_mix hpm hp₀ hm₀ hp hm]

/-- Each sign is fair and independent of the full observation sigma
algebra at the source start, when both likelihoods start at one. -/
theorem sourceSignChoice_apply_sign_past [IsFiniteMeasure P]
    (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω)) (s : ℝ)
    {plus minus : Ω → ℝ}
    (hpm : Measurable plus) (hmm : Measurable minus)
    (hpi : Integrable plus P) (hmi : Integrable minus P)
    (hp₀ : ∀ ω, 0 ≤ plus ω) (hm₀ : ∀ ω, 0 ≤ minus ω)
    (hp₁ : (∫ ω, plus ω ∂P) = 1) (hm₁ : (∫ ω, minus ω ∂P) = 1)
    (hp : (1 : Ω → ℝ) =ᵐ[P] P[plus | ℱ s])
    (hm : (1 : Ω → ℝ) =ᵐ[P] P[minus | ℱ s])
    (e : Bool) {B : Set Ω} (hB : MeasurableSet[ℱ s] B) :
    sourceSignChoice P plus minus ({e} ×ˢ B) = (1 / 2 : ℝ≥0∞) * P B := by
  have hS : MeasurableSet ({e} ×ˢ B) := (measurableSet_singleton e).prod (ℱ.le s B hB)
  have hget {K : Ω → ℝ} (h : (likelihoodMeasure P K).trim (ℱ.le s) = P.trim (ℱ.le s)) :
      likelihoodMeasure P K B = P B := by
    have h' := congrArg (fun (μ : @Measure Ω (ℱ s)) => μ B) h
    simpa only [trim_measurableSet_eq (ℱ.le s) hB] using h'
  have hQp := hget (likelihoodMeasure_trim_eq_of_condExp_one ℱ s hpm hpi hp₀ hp₁ hp)
  have hQm := hget (likelihoodMeasure_trim_eq_of_condExp_one ℱ s hmm hmi hm₀ hm₁ hm)
  have hmeas (ε : Bool) : Measurable (fun ω : Ω => (ε, ω)) := by fun_prop
  have hpre (ε : Bool) : (fun ω : Ω => (ε, ω)) ⁻¹' ({e} ×ˢ B) = if ε = e then B else ∅ := by
    ext ω
    change (ε = e ∧ ω ∈ B) ↔ ω ∈ (if ε = e then B else ∅)
    by_cases h : ε = e <;> simp [h]
  rw [sourceSignChoice, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    Measure.map_apply (hmeas true) hS, Measure.map_apply (hmeas false) hS, hpre, hpre]
  cases e <;> simp [hQp, hQm]

end SBM
