import SBM.TestedFourthMoment

open MeasureTheory

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Uniform fourth moments control the second moment of a product. -/
theorem testedProduct_secondMoment {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ}
    (hF : Integrable (fun ω => f ω ^ 4) P ∧ (∫ ω, f ω ^ 4 ∂P) ≤ B)
    (hG : Integrable (fun ω => g ω ^ 4) P ∧ (∫ ω, g ω ^ 4 ∂P) ≤ C) :
    Integrable (fun ω => (f ω * g ω) ^ 2) P ∧
      (∫ ω, (f ω * g ω) ^ 2 ∂P) ≤ (B + C) / 2 := by
  have hDom := (hF.1.add hG.1).const_mul (1 / 2 : ℝ)
  have hLe (ω : Ω) : (f ω * g ω) ^ 2 ≤ 1 / 2 * (f ω ^ 4 + g ω ^ 4) := by
    nlinarith [sq_nonneg (f ω ^ 2 - g ω ^ 2)]
  have hI := hDom.mono' ((hf.mul hg).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hLe ω)
  refine ⟨hI, (integral_mono hI hDom hLe).trans ?_⟩
  rw [integral_const_mul]
  change 1 / 2 * (∫ ω, f ω ^ 4 + g ω ^ 4 ∂P) ≤ (B + C) / 2
  rw [integral_add hF.1 hG.1]
  linarith [hF.2, hG.2]

end SBM
