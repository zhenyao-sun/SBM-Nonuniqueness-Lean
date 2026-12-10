import SBM.ConditionalMomentTests

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- A bounded likelihood multiplies each nonnegative moment
by at most its upper bound. -/
theorem integral_likelihoodMeasure_le_of_bound {L Z : Ω → ℝ}
    (hL : Measurable L) (hL₀ : ∀ ω, 0 ≤ L ω) {M : ℝ}
    (hLb : ∀ᵐ ω ∂P, L ω ≤ M) (hZ : Integrable Z P)
    (hZ₀ : 0 ≤ᵐ[P] Z) :
    (∫ ω, Z ω ∂likelihoodMeasure P L) ≤ M * ∫ ω, Z ω ∂P := by
  rw [likelihoodMeasure, integral_withDensity_eq_integral_toReal_smul
    hL.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) Z]
  simp only [ENNReal.toReal_ofReal (hL₀ _), smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_mono_ae (integrable_likelihoodMeasure_of_bounded hL hL₀ hLb hZ).2 (hZ.const_mul M)
  filter_upwards [hLb, hZ₀] with ω hω hz
  exact mul_le_mul_of_nonneg_right hω hz

/-- Perturbing a real increment by a deterministically bounded drift
controls both the square difference and the third moment. -/
theorem pow_drift_perturbation_le {x d B : ℝ} (h : |d| ≤ B) :
    |(x - d) ^ 2 - x ^ 2| ≤ 2 * B * |x| + B ^ 2 ∧
      |x - d| ^ 3 ≤ 4 * (|x| ^ 3 + B ^ 3) := by
  have hB := (abs_nonneg d).trans h
  constructor
  · rw [show (x - d) ^ 2 - x ^ 2 = d ^ 2 - 2 * x * d by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    have hsq := pow_le_pow_left₀ (abs_nonneg d) h 2
    rw [sq_abs] at hsq
    have hprod := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * |x|)
    linarith
  · have hsum := (abs_sub x d).trans (add_le_add_left h _)
    refine (pow_le_pow_left₀ (abs_nonneg _) hsum 3).trans ?_
    nlinarith only [mul_nonneg (add_nonneg (abs_nonneg x) hB) (sq_nonneg (|x| - B))]

end SBM
