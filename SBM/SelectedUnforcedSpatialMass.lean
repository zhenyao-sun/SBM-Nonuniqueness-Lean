import SBM.RegularizedSpatialMass
import SBM.RegularizedEquation

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The true unforced mild field has an integrable spatial slice
under its pointwise almost-sure nonnegativity. No simultaneous
choice of a nonnegative modification is needed for this conclusion. -/
theorem WhiteNoise.integrable_unforced_mild_spatial_slice (W : WhiteNoise F)
    {η t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Integrable f)
    (u : Field Ω) (hu : Measurable (fun p : Ω × ℝ => u p.1 t p.2))
    (hPos : ∀ y, 0 ≤ᵐ[P] fun ω => u ω t y)
    (hMild : ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t y ∧
      ∀ᵐ ω ∂P, u ω t y = heatFlow f t y + W.walshIntegral.integral g ω) :
    Integrable (fun p : Ω × ℝ => u p.1 t p.2) (P.prod volume) := by
  let v (p : Ω × ℝ) := max (u p.1 t p.2) 0
  have hv : Measurable v := hu.max measurable_const
  have hEq (y : ℝ) : (fun ω => v (ω,y)) =ᵐ[P] fun ω => u ω t y :=
    (hPos y).mono fun _ h => max_eq_left h
  have hPoint (y : ℝ) : Integrable (fun ω => v (ω,y)) P ∧
      (∫ ω, v (ω,y) ∂P) = heatFlow f t y := by
    obtain ⟨g, _, he⟩ := hMild y
    have hIg := (Lp.memLp (W.walshIntegral.integral g)).integrable (by norm_num)
    have hi := (integrable_const (heatFlow f t y)).add hIg
    have hVeq := (hEq y).trans he
    refine ⟨hi.congr hVeq.symm, ?_⟩
    rw [integral_congr_ae hVeq, integral_add (integrable_const _) hIg,
      W.integral_walshIntegral_eq_zero, integral_const, measureReal_univ_eq_one, one_smul, add_zero]
  have hVI := integrable_spatialField_of_nonneg_mean hv (fun _ => le_max_right _ _)
    (fun y => (hPoint y).1) (integrable_heatFlow_L1 hf t) (fun y => (hPoint y).2)
  have hMeas : MeasurableSet {p : Ω × ℝ | v p = u p.1 t p.2} := measurableSet_eq_fun hv hu
  have he : ∀ᵐ ω ∂P, ∀ᵐ y : ℝ, v (ω,y) = u ω t y := by
    rw [Measure.ae_ae_comm hMeas]
    exact ae_of_all _ hEq
  exact hVI.congr ((Measure.ae_prod_iff_ae_ae hMeas).2 he)

end SBM
