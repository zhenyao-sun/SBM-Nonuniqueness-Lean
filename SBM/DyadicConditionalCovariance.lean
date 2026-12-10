import SBM.DyadicPrefixCovariance
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open MeasureTheory ProbabilityTheory Filter

namespace SBM

/-- An affine conditional heat-moment relation yields the exact
covariance of the centered spatial moments. -/
theorem covariance_of_affine_condExp
    {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X Y : Ω → ℝ} (hX : MemLp X 2 Q) (hY : MemLp Y 2 Q)
    (hXm : StronglyMeasurable[m] X) {a b : ℝ}
    (h : Q[Y | m] =ᵐ[Q] fun ω => a * X ω + b) :
    (∫ ω, (X ω - ∫ υ, X υ ∂Q) * (Y ω - ∫ υ, Y υ ∂Q) ∂Q) =
      a * ∫ ω, (X ω - ∫ υ, X υ ∂Q) ^ 2 ∂Q := by
  let x := ∫ ω, X ω ∂Q
  let y := ∫ ω, Y ω ∂Q
  let U (ω : Ω) := X ω - x
  let V (ω : Ω) := Y ω - y
  have hXi := hX.integrable (by norm_num)
  have hYi := hY.integrable (by norm_num)
  have hy : y = a * x + b := by
    rw [show y = ∫ ω, Q[Y | m] ω ∂Q from (integral_condExp hm).symm,
      integral_congr_ae h, integral_add (hXi.const_mul a) (integrable_const b),
      integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul]
  have hV : MemLp V 2 Q := hY.sub (memLp_const y)
  have hU : MemLp U 2 Q := hX.sub (memLp_const x)
  have hUm : StronglyMeasurable[m] U := hXm.sub stronglyMeasurable_const
  have hC : Q[V | m] =ᵐ[Q] fun ω => a * U ω := by
    filter_upwards [condExp_sub hYi (integrable_const y) m, h] with ω he hr
    change Q[Y - (fun _ => y) | m] ω = _
    rw [he, Pi.sub_apply, condExp_const hm, hr]
    dsimp only [U]
    rw [hy]
    ring
  change (∫ ω, (U * V) ω ∂Q) = _
  rw [← integral_condExp hm]
  have hpull := condExp_mul_of_stronglyMeasurable_left hUm (hU.integrable_mul hV)
    (hV.integrable (by norm_num))
  calc
    _ = ∫ ω, (U * Q[V | m]) ω ∂Q := integral_congr_ae hpull
    _ = ∫ ω, a * U ω ^ 2 ∂Q := by
      apply integral_congr_ae
      filter_upwards [hC] with ω he
      rw [Pi.mul_apply, he]
      ring
    _ = _ := integral_const_mul _ _

/-- The centered moments on the dyadic clock satisfy the triangular
decay estimate and therefore have linear prefix second moments. -/
theorem dyadic_centered_moment_prefix
    {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (n : ℕ) (R : ℕ → Ω → ℝ) (ℱ : ℕ → MeasurableSpace Ω)
    (hℱ : ∀ i, ℱ i ≤ mΩ)
    (hR : ∀ i < n, MemLp (R i) 2 Q) (hRm : ∀ i, StronglyMeasurable[ℱ i] (R i))
    {C : ℝ} (hC : 0 ≤ C)
    (hVar : ∀ i < n, (∫ ω, (R i ω - ∫ υ, R i υ ∂Q) ^ 2 ∂Q) ≤ C)
    (hCE : ∀ i < n, ∀ j ≤ i,
      Q[R j | ℱ i] =ᵐ[Q] fun ω => (1 / 2 : ℝ) ^ (i - j) * R i ω + (1 - (1 / 2 : ℝ) ^ (i - j))) :
    (∫ ω, (∑ i ∈ Finset.range n, (R i ω - ∫ υ, R i υ ∂Q)) ^ 2 ∂Q) ≤ 5 * C * n := by
  let X (i : ℕ) (ω : Ω) := R i ω - ∫ υ, R i υ ∂Q
  have hX (i : ℕ) (hi : i < n) : MemLp (X i) 2 Q := (hR i hi).sub (memLp_const _)
  have hCov (i : ℕ) (hi : i < n) (j : ℕ) (hji : j ≤ i) :
      |∫ ω, X i ω * X j ω ∂Q| ≤ (1 / 2 : ℝ) ^ (i - j) * C := by
    have he := covariance_of_affine_condExp (hℱ i) (hR i hi) (hR j (hji.trans_lt hi))
      (hRm i) (hCE i hi j hji)
    rw [show (∫ ω, X i ω * X j ω ∂Q) = _ from he,
      abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _)))]
    exact mul_le_mul_of_nonneg_left (hVar i hi) (by positivity)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_comm (n : ℝ) C] using
    dyadic_secondMoment_prefix_le X (fun _ => C) n hX (fun _ _ => hC) hCov

end SBM
