import SBM.RationalNoisePaths
import SBM.WhiteNoiseCoordinateContinuity

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

theorem WhiteNoise.rationalCoordinate_fourthMoment (W : WhiteNoise F)
    (B : Ω → BrownianCoordinatePathSpace) (hB : W.HasRationalSpatialNoisePaths B)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let X (ω : Ω) := B ω k ⟨t, ht⟩
    let v := t * (volume (Ioc ((rationalSpatialEndpoints k).1 : ℝ)
      ((rationalSpatialEndpoints k).2 : ℝ))).toReal
    Integrable (fun ω => X ω ^ 4) P ∧ (∫ ω, X ω ^ 4 ∂P) = 3 * v ^ 2 := by
  intro X v
  let r := rationalSpatialRectangle k 0 t le_rfl ht
  have hEq : X =ᵐ[P] W.value r := by
    simpa only [X, r, hB.2.2.1, sub_zero] using hB.2.2.2 k 0 t le_rfl ht
  have hXm : Measurable X := (hB.2.1 k ⟨t, ht⟩).mono (F.filtration.le _) le_rfl
  have hVar : rectangleCovariance r r = v := by
    rw [rectangleCovariance_eq]
    simp only [max_self, min_self]
    change (max (t - 0) 0) * (volume (r.spatial ∩ r.spatial)).toReal = _
    simp [v, r, rationalSpatialRectangle, ht]
  have hmap : Measure.map X P = gaussianReal 0 v.toNNReal := by
    rw [Measure.map_congr hEq, W.map_value, hVar]
  have hInt : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v.toNNReal) := by
    have hLp := memLp_id_gaussianReal' (μ := 0) (v := v.toNNReal) 4 (by simp)
    simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, id_eq]
      using (hLp.integrable_norm_pow' (p := 4))
  have hPow : Measurable (fun x : ℝ => x ^ 4) := measurable_id.pow_const 4
  refine ⟨?_, ?_⟩
  · apply (integrable_map_measure hPow.aestronglyMeasurable hXm.aemeasurable).mp
    rwa [hmap]
  · rw [← integral_map hXm.aemeasurable hPow.aestronglyMeasurable, hmap,
      integral_gaussian_fourth_centered, Real.coe_toNNReal _ (mul_nonneg ht ENNReal.toReal_nonneg)]

end SBM
