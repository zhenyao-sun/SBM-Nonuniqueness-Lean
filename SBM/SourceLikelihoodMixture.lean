import SBM.LikelihoodBasis
import Mathlib.Probability.HasLaw

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Opposite nonnegative affine terminal likelihoods average to the
original measure exactly. The same identity holds for every
measurable observable of the tilted sample. -/
theorem likelihoodMeasure_opposite_affine_mix {plus minus V : Ω → ℝ} {a : ℝ}
    (hpm : Measurable plus)
    (hp₀ : ∀ᵐ ω ∂P, 0 ≤ plus ω) (hm₀ : ∀ᵐ ω ∂P, 0 ≤ minus ω)
    (hplus : plus =ᵐ[P] fun ω => 1 + a * V ω)
    (hminus : minus =ᵐ[P] fun ω => 1 - a * V ω) :
    (1 / 2 : ℝ≥0∞) • (likelihoodMeasure P plus + likelihoodMeasure P minus) = P := by
  have hden : (fun ω => ENNReal.ofReal (plus ω)) + (fun ω => ENNReal.ofReal (minus ω)) =ᵐ[P]
      (fun _ => (2 : ℝ≥0∞)) := by
    filter_upwards [hplus, hminus, hp₀, hm₀] with ω hp hm hp₀ hm₀
    have h : plus ω + minus ω = 2 := by rw [hp, hm]; ring
    rw [Pi.add_apply, ← ENNReal.ofReal_add hp₀ hm₀, h, ENNReal.ofReal_ofNat]
  rw [likelihoodMeasure, likelihoodMeasure, ← withDensity_add_left hpm.ennreal_ofReal,
    withDensity_congr_ae hden, withDensity_const, smul_smul]
  rw [one_div, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), one_smul]

theorem likelihoodMeasure_map_opposite_affine_mix {E : Type*} [MeasurableSpace E]
    {plus minus V : Ω → ℝ} {a : ℝ} (hpm : Measurable plus)
    (hp₀ : ∀ᵐ ω ∂P, 0 ≤ plus ω) (hm₀ : ∀ᵐ ω ∂P, 0 ≤ minus ω)
    (hplus : plus =ᵐ[P] fun ω => 1 + a * V ω)
    (hminus : minus =ᵐ[P] fun ω => 1 - a * V ω)
    {X : Ω → E} (hX : Measurable X) :
    (1 / 2 : ℝ≥0∞) • ((likelihoodMeasure P plus).map X + (likelihoodMeasure P minus).map X) = P.map X := by
  rw [← Measure.map_add _ _ hX, ← Measure.map_smul,
    likelihoodMeasure_opposite_affine_mix hpm hp₀ hm₀ hplus hminus]

/-- A likelihood whose conditional mean is one at the start preserves
the entire law on the sigma algebra at that time. -/
theorem likelihoodMeasure_trim_eq_of_condExp_one
    [IsFiniteMeasure P]
    (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω)) (s : ℝ)
    {L : Ω → ℝ} (hL : Measurable L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hmean : (∫ ω, L ω ∂P) = 1)
    (hD : (1 : Ω → ℝ) =ᵐ[P] P[L | ℱ s]) :
    (likelihoodMeasure P L).trim (ℱ.le s) = P.trim (ℱ.le s) := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  refine @Measure.ext Ω (ℱ s) _ _ ?_
  intro A hA
  rw [trim_measurableSet_eq (ℱ.le s) hA, trim_measurableSet_eq (ℱ.le s) hA]
  have h := setIntegral_likelihoodMeasure ℱ s hL hLi hL₀
    (Z := (1 : Ω → ℝ)) stronglyMeasurable_const (by simpa only [mul_one] using hLi) hD hA
  change (∫ ω in A, (1 : ℝ) ∂Q) = ∫ ω in A, (1 : ℝ) * 1 ∂P at h
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q A) (measure_ne_top P A)).mp h

end SBM
