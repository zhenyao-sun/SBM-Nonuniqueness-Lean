import SBM.L2MeasureDomination
import SBM.SelectionEnergy

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SBM

theorem tendsto_dyadicRadius_zero :
    Tendsto SelectionPacking.dyadicRadius atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply h.congr
  intro n
  rw [SelectionPacking.dyadicRadius, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, one_div]

/-- The fixed-time primitive bound for either chronological replay
forces its L² norm to vanish as the dyadic level increases. -/
theorem tendsto_replayPrimitive_eLpNorm_zero
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    (R : ∀ n, Ω n → ℝ) (hR : ∀ n, MemLp (R n) 2 (P n))
    {t B : ℝ}
    (hBudget : ∀ n,
      (∫ ω, R n ω ^ 2 ∂P n) ≤ 2 * (t + SelectionPacking.dyadicRadius n) * B ^ 2 * SelectionPacking.dyadicRadius n) :
    Tendsto (fun n => eLpNorm (R n) 2 (P n)) atTop (𝓝 0) := by
  let X (n : ℕ) := (hR n).toLp (R n)
  let D (n : ℕ) := 2 * (t + SelectionPacking.dyadicRadius n) * B ^ 2 * SelectionPacking.dyadicRadius n
  have h0 : Tendsto D atTop (𝓝 0) := by
    have h := tendsto_dyadicRadius_zero
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := 2)).mul (h.const_add t) |>.mul (tendsto_const_nhds (x := B ^ 2))).mul h
  have hNorm (n : ℕ) : ‖X n‖ ≤ Real.sqrt (D n) := by
    have hSq : ‖X n‖ ^ 2 ≤ D n := by
      have hEq : (fun ω => X n ω ^ 2) =ᵐ[P n] fun ω => R n ω ^ 2 :=
        (hR n).coeFn_toLp.mono (fun _ h => congrArg (fun x : ℝ => x ^ 2) h)
      rw [norm_sq_L2_eq_integral, integral_congr_ae hEq]
      exact hBudget n
    exact Real.le_sqrt_of_sq_le hSq
  have hLim : Tendsto (fun n => ‖X n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hNorm
      (by simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h0)
  have hEnn := (ENNReal.continuous_ofReal.tendsto 0).comp hLim
  have he (n : ℕ) : ENNReal.ofReal ‖X n‖ = eLpNorm (R n) 2 (P n) := by
    rw [ofReal_norm_eq_enorm, Lp.enorm_def, eLpNorm_congr_ae (hR n).coeFn_toLp]
  rw [ENNReal.ofReal_zero] at hEnn
  exact hEnn.congr he

end SBM
