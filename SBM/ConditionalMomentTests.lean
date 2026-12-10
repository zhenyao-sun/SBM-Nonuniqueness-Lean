import SBM.TiltedWalshCompensation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Probability.ConditionalExpectation

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsFiniteMeasure P]

/-- A zero conditional first moment gives zero pairing against a
bounded measurable complex test. -/
theorem integral_test_mul_eq_zero_of_condExp (hm : m ≤ mΩ) {X : Ω → ℝ}
    (hX : Integrable X P) (hzero : P[X | m] =ᵐ[P] 0) {H : Ω → ℂ}
    (hH : Measurable[m] H) {K : ℝ} (hK : ∀ ω, ‖H ω‖ ≤ K) :
    (∫ ω, H ω * (X ω : ℂ) ∂P) = 0 := by
  have hH' := hH.mono hm le_rfl
  have hI : Integrable (fun ω => H ω * (X ω : ℂ)) P := by
    apply (hX.norm.const_mul K).mono'
      (hH'.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hX.1))
    exact ae_of_all _ fun ω => by
      rw [Pi.mul_apply, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hK ω) (norm_nonneg _)
  have htest {B : Ω → ℝ} (hB : Measurable[m] B) (hb : ∀ ω, ‖B ω‖ ≤ K) :
      (∫ ω, B ω * X ω ∂P) = 0 := by
    have hBX : Integrable (B * X) P := by
      apply (hX.norm.const_mul K).mono' ((hB.mono hm le_rfl).aestronglyMeasurable.mul hX.1)
      exact ae_of_all _ fun ω => by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul_of_nonneg_right (hb ω) (norm_nonneg _)
    change (∫ ω, (B * X) ω ∂P) = 0
    rw [← integral_condExp hm (f := B * X)]
    have hpull := condExp_mul_of_stronglyMeasurable_left hB.stronglyMeasurable hBX hX
    have hprod : P[B * X | m] =ᵐ[P] (0 : Ω → ℝ) := hpull.trans
      (hzero.mono fun ω h => by rw [Pi.mul_apply, h, Pi.zero_apply, mul_zero])
    rw [integral_congr_ae hprod]
    simp
  apply Complex.ext
  · change RCLike.re (∫ ω, H ω * (X ω : ℂ) ∂P) = 0
    rw [← integral_re hI]
    calc
      _ = ∫ ω, (Complex.re ∘ H) ω * X ω ∂P := by
        apply integral_congr_ae
        exact ae_of_all _ fun ω => by
          change (H ω * (X ω : ℂ)).re = _
          simp [Complex.mul_re]
      _ = _ := htest (Complex.measurable_re.comp hH)
        (fun ω => (Complex.abs_re_le_norm _).trans (hK ω))
  · change RCLike.im (∫ ω, H ω * (X ω : ℂ) ∂P) = 0
    rw [← integral_im hI]
    calc
      _ = ∫ ω, (Complex.im ∘ H) ω * X ω ∂P := by
        apply integral_congr_ae
        exact ae_of_all _ fun ω => by
          change (H ω * (X ω : ℂ)).im = _
          simp [Complex.mul_im]
      _ = _ := htest (Complex.measurable_im.comp hH)
        (fun ω => (Complex.abs_im_le_norm _).trans (hK ω))

omit [IsFiniteMeasure P] in
/-- Integration against the likelihood measure multiplies a complex
test by the real density. -/
theorem integral_likelihoodMeasure_complex {L : Ω → ℝ} (hL : Measurable L)
    (hL₀ : ∀ ω, 0 ≤ L ω) (Y : Ω → ℂ) :
    (∫ ω, Y ω ∂likelihoodMeasure P L) = ∫ ω, (L ω : ℂ) * Y ω ∂P := by
  rw [likelihoodMeasure, integral_withDensity_eq_integral_toReal_smul hL.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hL₀ _), Complex.real_smul]

end SBM
