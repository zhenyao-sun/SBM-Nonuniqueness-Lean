import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Bounded nonnegative spatial tests that converge almost everywhere
can be passed through the expected weighted exponential pairing.
The random mass only needs spatial integrability almost surely. -/
theorem tendsto_critical_weighted_pairing
    {U : Ω → ℝ → ℝ} (hUm : Measurable (Function.uncurry U))
    (hUI : ∀ᵐ ω ∂P, Integrable (U ω)) (hU₀ : ∀ᵐ ω ∂P, ∀ x, 0 ≤ U ω x)
    {Y : Ω → ℝ} (hY : Integrable Y P)
    {q : ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hfm : ∀ n, Measurable (f n))
    (hf : ∀ n x, f n x ∈ Icc 0 q)
    (hfg : ∀ᵐ x : ℝ ∂volume, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ ω, Real.exp (-(∫ x, f n x * U ω x)) * Y ω ∂P)
      atTop (𝓝 (∫ ω, Real.exp (-(∫ x, g x * U ω x)) * Y ω ∂P)) := by
  have hMeas (n : ℕ) : Measurable (fun ω => ∫ x, f n x * U ω x) :=
    (((hfm n).comp measurable_snd).mul hUm).stronglyMeasurable.integral_prod_right'.measurable
  refine tendsto_integral_of_dominated_convergence (fun ω => |Y ω|)
    (fun n => ((Real.continuous_exp.measurable.comp (hMeas n).neg).aestronglyMeasurable.mul hY.aestronglyMeasurable)) hY.abs ?_ ?_
  · intro n
    filter_upwards [hU₀] with ω ho
    have hs : 0 ≤ ∫ x, f n x * U ω x := integral_nonneg fun x => mul_nonneg (hf n x).1 (ho x)
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (abs_nonneg _) he
  · filter_upwards [hUI, hU₀] with ω hi ho
    have hLimit : Tendsto (fun n => ∫ x, f n x * U ω x) atTop (𝓝 (∫ x, g x * U ω x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => q * U ω x) (fun n =>
        ((hfm n).mul (hUm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (hi.const_mul _) ?_ (hfg.mono fun x hx => hx.mul_const _)
      intro n
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hf n x).1 (ho x))]
        exact mul_le_mul_of_nonneg_right (hf n x).2 (ho x)
    exact ((Real.continuous_exp.tendsto _).comp hLimit.neg).mul_const _

end SBM
