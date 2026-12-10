import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter

namespace SBM

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure X} [SFinite ν]

/-- A deterministic integrable weight and uniformly integrable rows
give an absolutely integrable product, including on a fixed event. -/
theorem integrable_weighted_field
    (U : Ω × X → ℝ) (hU : Measurable U) (w : X → ℝ) (hw : Measurable w)
    (hwi : Integrable w ν) {M : ℝ}
    (hUi : ∀ x, Integrable (fun ω => U (ω, x)) P)
    (hUb : ∀ x, (∫ ω, |U (ω, x)| ∂P) ≤ M) (A : Set Ω) :
    Integrable (fun z => w z.2 * U z) ((P.restrict A).prod ν) := by
  let f (z : Ω × X) := w z.2 * U z
  let Q := P.restrict A
  have hf : Measurable f := (hw.comp measurable_snd).mul hU
  apply (integrable_prod_iff' (μ := Q) (ν := ν) hf.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun x => ((hUi x).const_mul (w x)).integrableOn, ?_⟩
  have hM (x : X) : (∫ ω, ‖f (ω, x)‖ ∂Q) ≤ |w x| * M := by
    simp only [f, Real.norm_eq_abs, abs_mul, integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (setIntegral_le_integral (hUi x).abs (ae_of_all _ fun _ => abs_nonneg _)).trans (hUb x)
  refine (hwi.abs.mul_const M).mono'
    (((hf.norm).comp measurable_swap).aestronglyMeasurable.integral_prod_right') ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hM x

/-- Project a weighted field integral to a fixed event. -/
theorem setIntegral_weighted_field_comm
    (U : Ω × X → ℝ) (hU : Measurable U) (w : X → ℝ) (hw : Measurable w)
    (hwi : Integrable w ν) {M : ℝ}
    (hUi : ∀ x, Integrable (fun ω => U (ω, x)) P)
    (hUb : ∀ x, (∫ ω, |U (ω, x)| ∂P) ≤ M) (A : Set Ω) :
    (∫ ω in A, ∫ x, w x * U (ω, x) ∂ν ∂P) =
      ∫ x, w x * (∫ ω in A, U (ω, x) ∂P) ∂ν := by
  have hi := integrable_weighted_field U hU w hw hwi hUi hUb A
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  exact integral_congr_ae (ae_of_all _ fun x => integral_const_mul (w x) (fun ω => U (ω, x)))

/-- The absolute expectation of a tested field is bounded by its
deterministic weight's L¹ mass times the uniform row bound. -/
theorem integral_abs_weighted_field_le
    (U : Ω × X → ℝ) (hU : Measurable U) (w : X → ℝ) (hw : Measurable w)
    (hwi : Integrable w ν) {M : ℝ}
    (hUi : ∀ x, Integrable (fun ω => U (ω, x)) P)
    (hUb : ∀ x, (∫ ω, |U (ω, x)| ∂P) ≤ M) :
    Integrable (fun ω => ∫ x, w x * U (ω, x) ∂ν) P ∧
      (∫ ω, |∫ x, w x * U (ω, x) ∂ν| ∂P) ≤ (∫ x, |w x| ∂ν) * M := by
  have hi := integrable_weighted_field U hU w hw hwi hUi hUb (univ : Set Ω)
  rw [Measure.restrict_univ] at hi
  refine ⟨hi.integral_prod_left, ?_⟩
  calc
    _ ≤ ∫ ω, ∫ x, |w x * U (ω, x)| ∂ν ∂P := integral_mono hi.integral_prod_left.abs hi.abs.integral_prod_left
      (fun ω => by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => w x * U (ω, x)) )
    _ = ∫ x, |w x| * (∫ ω, |U (ω, x)| ∂P) ∂ν := by
      rw [← integral_prod _ hi.abs, integral_prod_symm _ hi.abs]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [abs_mul, integral_const_mul])
    _ ≤ _ := by
      rw [← integral_mul_const]
      refine integral_mono ?_ (hwi.abs.mul_const M) fun x => mul_le_mul_of_nonneg_left (hUb x) (abs_nonneg _)
      have hh := hi.abs.integral_prod_right
      simpa only [abs_mul, integral_const_mul] using hh

end SBM
