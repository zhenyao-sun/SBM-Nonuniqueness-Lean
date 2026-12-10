import SBM.SelectionAnnularMass

open Filter MeasureTheory Set

namespace SBM

/-- Spatial Cauchy–Schwarz for one frozen comparison slice. The gap density is
normalized by its own mass before taking any expectation over paths. -/
theorem abs_spatial_response_rate_le {D Z j σ : ℝ → ℝ} {M q : ℝ}
    (hD : Integrable D) (hZ : Integrable Z)
    (hD₀ : ∀ᵐ x ∂volume, 0 ≤ D x) (hZ₀ : ∀ᵐ x ∂volume, 0 ≤ Z x)
    (hM : (∫ x, Z x) = M) (hq : 0 < q) (hqM : q ≤ M)
    (hj : ∀ᵐ x ∂volume, j x ^ 2 ≤ Z x) (hσ : ∀ᵐ x ∂volume, σ x ^ 2 ≤ 2 * D x)
    (hjs : AEStronglyMeasurable (fun x => j x * σ x)) :
    |(∫ x, j x * σ x) / M| ≤
      (Real.sqrt 2 / Real.sqrt q) * Real.sqrt (∫ x, D x) := by
  have hM₀ := hq.trans_le hqM
  have hρ : (∫ x, Z x / M) = 1 := by
    rw [integral_div, hM, div_self hM₀.ne']
  have h := SelectionAnnularMass.stopped_drift_on_set_le
    (μ := volume) (D := D) (ρ := fun x => Z x / M)
    (F := fun x => j x * σ x / M)
    hD (hZ.div_const _) hD₀
    (hZ₀.mono fun _ hx => div_nonneg hx hM₀.le)
    (B := univ) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (by simpa only [div_eq_mul_inv, Measure.restrict_univ] using hjs.mul_const M⁻¹)
    (by
      rw [Measure.restrict_univ]
      filter_upwards [hZ₀, hj, hσ] with x hZx hjx hσx
      change |j x * σ x / M| ≤ (Real.sqrt 2 / Real.sqrt q) * (Real.sqrt (D x) * Real.sqrt (Z x / M))
      rw [mul_comm (j x) (σ x)]
      exact SelectionAnnularMass.stopped_drift_pointwise hZx hq hqM hσx hjx)
  have hb := h.2
  simp only [setIntegral_univ] at hb
  rw [hρ, Real.sqrt_one, mul_one] at hb
  rw [← integral_div]
  exact (abs_integral_le_integral_abs).trans hb

/-- The reciprocal of the power-law mass floor produces the time weight
in the expected response estimate. -/
theorem response_floor_weight {c h κ : ℝ} (hc : 0 < c) (hh : 0 < h) :
    Real.sqrt 2 / Real.sqrt (c * h ^ (1 + κ)) =
      Real.sqrt (2 / c) * h ^ (-(1 + κ) / 2) := by
  rw [Real.sqrt_mul hc.le, Real.sqrt_div (by norm_num : 0 ≤ (2 : ℝ)),
    Real.sqrt_eq_rpow (h ^ (1 + κ)), ← Real.rpow_mul hh.le]
  rw [show -(1 + κ) / 2 = -((1 + κ) * (1 / 2)) by ring, Real.rpow_neg hh.le]
  ring

end SBM
