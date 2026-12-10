import SBM.ConditionalMomentTests
import SBM.GaussianIncrementMoments

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace SBM

variable {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- The centered squared Gaussian increment has zero conditional
expectation whenever the increment is independent of the past. -/
theorem condExp_centeredGaussianSquare {X : Ω → ℝ} (hm : m ≤ mΩ) (hXm : Measurable X)
    {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P)
    (hI : Indep ((borel ℝ).comap X) m P) :
    P[(fun ω => X ω ^ 2 - (v : ℝ)) | m] =ᵐ[P] 0 := by
  have hme : Measurable[(borel ℝ).comap X] (fun ω => X ω ^ 2 - (v : ℝ)) := by
    letI : MeasurableSpace Ω := (borel ℝ).comap X
    have hx : Measurable X := comap_measurable X
    exact (hx.pow_const 2).sub_const _
  have hmom := integral_sq_of_gaussian_increment hX
  have hint := (memLp_sq_of_gaussian_increment hX).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hzero : (∫ ω, X ω ^ 2 - (v : ℝ) ∂P) = 0 := by
    rw [integral_sub hint (integrable_const _), integral_const, measureReal_univ_eq_one, one_smul, hmom, sub_self]
  exact (condExp_indep_eq hXm.comap_le hm hme.stronglyMeasurable hI).trans
    (ae_of_all _ fun _ => hzero)

/-- The centered square has second moment twice the square of the
variance, including variance zero. -/
theorem integral_centeredGaussianSquare_sq {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    (∫ ω, (X ω ^ 2 - (v : ℝ)) ^ 2 ∂P) = 2 * (v : ℝ) ^ 2 := by
  have h4i : Integrable (fun ω => X ω ^ 4) P := by
    apply ((memLp_of_gaussian_increment hX 4 (by simp)).integrable_norm_pow' (p := 4)).congr
    exact ae_of_all _ fun ω => by
      change ‖X ω‖ ^ 4 = X ω ^ 4
      rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  have h2i := (memLp_sq_of_gaussian_increment hX).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let f : Ω → ℝ := fun ω => X ω ^ 4
  let g : Ω → ℝ := fun ω => 2 * (v : ℝ) * X ω ^ 2
  let c : Ω → ℝ := fun _ => (v : ℝ) ^ 2
  have hfun : (fun ω => (X ω ^ 2 - (v : ℝ)) ^ 2) = (f - g) + c := by
    ext ω
    simp only [Pi.add_apply, Pi.sub_apply, f, g, c]
    ring
  have hgi : Integrable g P := h2i.const_mul _
  have hci : Integrable c P := integrable_const _
  rw [hfun, integral_add' (h4i.sub hgi) hci, integral_sub' h4i hgi]
  simp only [g, c, integral_const_mul, integral_fourth_of_gaussian_increment hX,
    integral_sq_of_gaussian_increment hX, integral_const, measureReal_univ_eq_one, one_smul]
  ring

end SBM
