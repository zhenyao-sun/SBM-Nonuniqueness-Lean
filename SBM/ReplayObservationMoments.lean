import SBM.ReplayRectangleObservation

open Filter MeasureTheory Set

namespace SBM

/-- A uniform pointwise square moment over a finite observation
measure gives the genuine product-space square integrability. -/
theorem memLp_observation_of_uniform_square
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [SFinite P] {ν : Measure X} [IsFiniteMeasure ν]
    {u : Ω × X → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ᵐ x ∂ν, Integrable (fun ω => u (ω,x)^2) P ∧
      (∫ ω, u (ω,x)^2 ∂P) ≤ B) :
    MemLp u 2 (P.prod ν) := by
  have hU := (hu.pow_const 2).aestronglyMeasurable (μ := P.prod ν)
  apply (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2
  apply (integrable_prod_iff' hU).2
  refine ⟨hB.mono fun _ h => h.1, ?_⟩
  have hM : Measurable (fun x => ∫ ω, ‖u (ω,x)^2‖ ∂P) :=
    (hu.pow_const 2).norm.stronglyMeasurable.integral_prod_left'.measurable
  apply Integrable.of_bound hM.aestronglyMeasurable B
  filter_upwards [hB] with x hx
  convert hx.2 using 1
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact integral_congr_ae (ae_of_all _ fun ω => Real.norm_of_nonneg (sq_nonneg _))

end SBM
