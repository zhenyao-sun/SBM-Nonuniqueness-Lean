import SBM.CriticalGapEntropyBracket
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set

namespace SBM

/-- The truncated Laplace integral is uniformly controlled both at zero
and away from zero, with the cutoff scale (1/K). -/
theorem entropy_laplace_integral_le {K u : ℝ} (hK : 1 ≤ K) (hu : 0 ≤ u) :
    (∫ q in (1 : ℝ)..K, Real.exp (-(q * u))) ≤ 2 / (u + K⁻¹) := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hDen : 0 < u + K⁻¹ := add_pos_of_nonneg_of_pos hu (inv_pos.mpr hK₀)
  have hc : Continuous (fun q : ℝ => Real.exp (-(q * u))) := by fun_prop
  by_cases hSmall : u ≤ K⁻¹
  · have hPt : (∫ q in (1 : ℝ)..K, Real.exp (-(q * u))) ≤ ∫ _ in (1 : ℝ)..K, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on hK (hc.intervalIntegrable _ _) intervalIntegrable_const
      exact fun q hq => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hq.1) hu))
    refine hPt.trans ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    apply (le_div_iff₀ hDen).2
    have h := mul_le_mul_of_nonneg_left hSmall hK₀.le
    rw [mul_inv_cancel₀ hK₀.ne'] at h
    nlinarith only [h, mul_inv_cancel₀ hK₀.ne', hDen.le]
  · have hu₀ : 0 < u := (inv_pos.mpr hK₀).trans (lt_of_not_ge hSmall)
    have hEq : (∫ q in (1 : ℝ)..K, Real.exp (-(q * u))) =
        (Real.exp (-u) - Real.exp (-(K * u))) / u := by
      have hd (q : ℝ) : HasDerivAt (fun q : ℝ => -Real.exp (-(q * u)) / u)
          (Real.exp (-(q * u))) q := by
        have h := (((hasDerivAt_id q).mul_const u).neg.exp.neg).div_const u
        convert h using 1
        simp only [id_eq, one_mul, mul_neg, neg_neg, Pi.neg_apply, div_eq_mul_inv, mul_assoc,
          mul_inv_cancel₀ hu₀.ne', mul_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
      simp [sub_div]
      ring
    rw [hEq]
    refine (div_le_div_of_nonneg_right (a := Real.exp (-u) - Real.exp (-(K * u))) (b := 1) ?_ hu₀.le).trans ?_
    · linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu), Real.exp_pos (-(K * u))]
    · apply (div_le_div_iff₀ hu₀ hDen).2
      linarith [le_of_not_ge hSmall]

/-- A local bracket lower bound gives the precise weighted Laplace
lower test on the small-total-gap event. -/
theorem critical_entropy_bracket_lower_of_mass
    {K p A a y z η : ℝ} (hK : 1 ≤ K) (hp : 0 < p) (hpa : p ≤ A)
    (hA : A ≤ Real.exp (K / 2)) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hMass : z * A ≤ K⁻¹) (hηK : η ≤ K⁻¹)
    (hBracket : p ^ 2 ≤ a * (4 * y + 2 * z * A + 8 * η)) :
    (1 / 20 : ℝ) * p * (∫ q in (1 : ℝ)..K, Real.exp (-(q * y))) ≤ a / p ∧
      p < Real.exp K := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hDen : 0 < y + K⁻¹ := add_pos_of_nonneg_of_pos hy (inv_pos.mpr hK₀)
  have hB : 4 * y + 2 * z * A + 8 * η ≤ 10 * (y + K⁻¹) := by linarith
  have hSq : p ^ 2 ≤ a * (10 * (y + K⁻¹)) :=
    hBracket.trans (mul_le_mul_of_nonneg_left hB ha)
  constructor
  · calc
      _ ≤ (1 / 20 : ℝ) * p * (2 / (y + K⁻¹)) :=
        mul_le_mul_of_nonneg_left (entropy_laplace_integral_le hK hy) (by positivity)
      _ ≤ _ := by
        rw [show (1 / 20 : ℝ) * p * (2 / (y + K⁻¹)) =
            p / (10 * (y + K⁻¹)) by field_simp; norm_num]
        apply (div_le_div_iff₀ (by positivity) hp).2
        simpa only [pow_two] using hSq
  · exact ((hpa.trans hA).trans_lt (Real.exp_lt_exp.mpr (by linarith)))

end SBM
