import SBM.TiltedMartingale
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace SBM

/-- Mean-square convergence under the reference law gives convergence
of expectations under any square-integrable nonnegative terminal
density. This is used for the unshifted partition bracket. -/
theorem tendsto_integral_likelihood_of_meanSquare
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → ℝ}
    (hD : Measurable D) (hD₀ : ∀ ω, 0 ≤ D ω) (hD₂ : MemLp D 2 P)
    (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ n, MemLp (X n) 2 P) (hY : MemLp Y 2 P)
    (hLim : Tendsto (fun n => ∫ ω, (X n ω - Y ω) ^ 2 ∂P) atTop (𝓝 0)) :
    let Q := likelihoodMeasure P D
    Tendsto (fun n => ∫ ω, X n ω ∂Q) atTop (𝓝 (∫ ω, Y ω ∂Q)) := by
  intro Q
  have hEq (Z : Ω → ℝ) : (∫ ω, Z ω ∂Q) = ∫ ω, D ω * Z ω ∂P := by
    change (∫ ω, Z ω ∂P.withDensity (fun ω => ENNReal.ofReal (D ω))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hD₀ _), smul_eq_mul]
  have hB (n : ℕ) : |(∫ ω, X n ω ∂Q) - ∫ ω, Y ω ∂Q| ≤
      Real.sqrt (∫ ω, D ω ^ 2 ∂P) * Real.sqrt (∫ ω, (X n ω - Y ω) ^ 2 ∂P) := by
    let Z (ω : Ω) := X n ω - Y ω
    have hz : MemLp Z 2 P := (hX n).sub hY
    have hi₁ : Integrable (fun ω => D ω * X n ω) P := hD₂.integrable_mul (hX n)
    have hi₂ : Integrable (fun ω => D ω * Y ω) P := hD₂.integrable_mul hY
    rw [hEq, hEq, ← integral_sub hi₁ hi₂]
    have he : (fun ω => D ω * X n ω) - (fun ω => D ω * Y ω) = fun ω => D ω * Z ω := by
      funext ω
      simp [Z, mul_sub]
    have heI : (∫ ω, D ω * X n ω - D ω * Y ω ∂P) = ∫ ω, D ω * Z ω ∂P :=
      congrArg (fun f : Ω → ℝ => ∫ ω, f ω ∂P) he
    rw [heI]
    refine abs_integral_le_integral_abs.trans ?_
    simp_rw [abs_mul, abs_of_nonneg (hD₀ _)]
    have hLpD : MemLp D (ENNReal.ofReal 2) P := by simpa using hD₂
    have hLpZ : MemLp (fun ω => |Z ω|) (ENNReal.ofReal 2) P := by simpa [Real.norm_eq_abs] using hz.norm
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
      (ae_of_all _ hD₀) (ae_of_all _ fun ω => abs_nonneg (Z ω)) hLpD hLpZ
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, sq_abs, Z] using hCS
  have hS : Tendsto (fun n => Real.sqrt (∫ ω, D ω ^ 2 ∂P) *
      Real.sqrt (∫ ω, (X n ω - Y ω) ^ 2 ∂P)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp hLim).const_mul (Real.sqrt (∫ ω, D ω ^ 2 ∂P))
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa only [Real.dist_eq] using hB n) hS

end SBM
