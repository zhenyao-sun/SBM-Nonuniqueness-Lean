import SBM.WalshEvenPredictableDensity

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A finite mixed fourth-moment budget controls the fourth moment of
the actual Walsh integral quadratically in that budget. -/
theorem WhiteNoise.walsh_fourthMoment_le_mixed (W : WhiteNoise F) (k : PredictableL2 F)
    {b : ℝ} (hb : 0 ≤ b) (hk : walshMixedEnergy 4 P k.val ≤ ENNReal.ofReal b) :
    let X : Ω → ℝ := W.walshIntegral.integral k
    MemLp X 4 P ∧ (∫ ω, X ω ^ 4 ∂P) ≤ (gaussianEvenStepConstant 2 * b) ^ 2 := by
  intro X
  have hfin : walshMixedEnergy 4 P k.val ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hk
  have h := W.walshIntegral_memLp_even_of_mixed (m := 2) (by decide) k (by simpa using hfin)
  have hX : MemLp X 4 P := by simpa only [X, Nat.reduceMul, Nat.cast_ofNat] using h.1
  have hnorm : eLpNorm X 4 P ^ 2 ≤ ENNReal.ofReal (gaussianEvenStepConstant 2 * b) := by
    rw [ENNReal.ofReal_mul (zero_le_one.trans (one_le_gaussianEvenStepConstant 2))]
    exact (by simpa only [X, Nat.reduceMul, Nat.cast_ofNat] using h.2 :
      eLpNorm X 4 P ^ 2 ≤ ENNReal.ofReal (gaussianEvenStepConstant 2) * walshMixedEnergy 4 P k.val)
      |>.trans (mul_le_mul_left' hk _)
  refine ⟨hX, ?_⟩
  have hi : Integrable (fun ω => X ω ^ 4) P := by
    have h' : MemLp X ((4 : ℕ) : ℝ≥0∞) P := by simpa using hX
    have hPow := h'.integrable_norm_pow'
    simpa only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show 0 ≤ (1 : ℝ) by norm_num)] using
      hPow.congr (ae_of_all _ fun ω => by simp [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ X ω ^ 4)])
  have he : (∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂P) = eLpNorm X 4 P ^ 4 := by
    have hh := lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := P) (f := X) (q := 4) (by norm_num)
    have hleft (ω : Ω) : ‖X ω‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (X ω ^ 4) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← enorm_pow,
        Real.enorm_of_nonneg (by positivity)]
    simp_rw [hleft] at hh
    simpa only [eLpNorm', ← ENNReal.rpow_natCast, ENNReal.toReal_ofNat,
      eLpNorm_eq_eLpNorm' (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ∞)] using hh
  have hC : 0 ≤ gaussianEvenStepConstant 2 * b := mul_nonneg (zero_le_one.trans (one_le_gaussianEvenStepConstant 2)) hb
  have hb' : eLpNorm X 4 P ^ 4 ≤ ENNReal.ofReal ((gaussianEvenStepConstant 2 * b) ^ 2) := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, ENNReal.ofReal_pow hC]
    exact pow_le_pow_left' hnorm 2
  rw [← he, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => by positivity)] at hb'
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hb'

end SBM
