import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace SBM

private theorem iteratedDeriv_succ_mul_id (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) (n : ℕ) :
    iteratedDeriv (n + 1) (fun x ↦ x * f x) =
      fun x ↦ x * iteratedDeriv (n + 1) f x + (n + 1 : ℝ) * iteratedDeriv n f x := by
  have hd (i : ℕ) : Differentiable ℝ (iteratedDeriv i f) :=
    hf.differentiable_iteratedDeriv i (by simp)
  induction n with
  | zero =>
    ext x
    rw [iteratedDeriv_one, deriv_fun_mul differentiableAt_fun_id (hf.differentiable (by simp) x)]
    simp [iteratedDeriv_one, add_comm]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    have hd₁ : DifferentiableAt ℝ (fun y ↦ y * iteratedDeriv (n + 1) f y) x :=
      differentiableAt_fun_id.mul (hd (n + 1) x)
    have hd₂ : DifferentiableAt ℝ (fun y ↦ (n + 1 : ℝ) * iteratedDeriv n f y) x :=
      (differentiableAt_const _).mul (hd n x)
    rw [deriv_fun_add hd₁ hd₂,
      deriv_fun_mul differentiableAt_fun_id (hd (n + 1) x),
      deriv_const_mul _ (hd n x), ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    simp only [deriv_id'', one_mul, Nat.cast_succ]
    ring

/-- The polynomial giving any natural moment of a centered Gaussian with
variance `v`, including the zero-variance Gaussian. -/
def centeredGaussianMoment (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1 : ℝ) * v * centeredGaussianMoment v n

theorem integral_gaussianReal_centered_pow (v : ℝ≥0) (n : ℕ) :
    (∫ x, x ^ n ∂gaussianReal 0 v) = centeredGaussianMoment v n := by
  let f := fun t : ℝ ↦ Real.exp ((v : ℝ) * t ^ 2 / 2)
  have hf : ContDiff ℝ ⊤ f := by dsimp [f]; fun_prop
  have hderiv : deriv f = fun t ↦ (v : ℝ) * (t * f t) := by
    ext t
    dsimp [f]
    rw [_root_.deriv_exp (by fun_prop)]
    simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id,
      Nat.cast_ofNat, DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul,
      deriv_fun_pow, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
    ring
  have hpow (k : ℕ) : (∫ x, x ^ k ∂gaussianReal 0 v) = iteratedDeriv k f 0 := by
    have h := iteratedDeriv_mgf_zero (X := fun x : ℝ ↦ x) (μ := gaussianReal 0 v) (by simp) k
    rw [mgf_fun_id_gaussianReal] at h
    simpa [f] using h.symm
  induction n using Nat.caseStrongRecOn with
  | zero => simp [centeredGaussianMoment]
  | ind n ih =>
    cases n with
    | zero => simp [centeredGaussianMoment]
    | succ n =>
      have ih' := ih n (Nat.le_succ n)
      rw [hpow] at ih'
      have hxf : ContDiff ℝ ⊤ (fun t ↦ t * f t) := contDiff_id.mul hf
      have hxf' : ContDiffAt ℝ (↑(n + 1 : ℕ)) (fun t ↦ t * f t) 0 :=
        hxf.contDiffAt.of_le le_top
      rw [hpow, iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul hxf',
        iteratedDeriv_succ_mul_id f hf n,
        centeredGaussianMoment, ← ih']
      simp
      ring

theorem integrable_gaussianReal_centered_pow (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x => x ^ n) (gaussianReal 0 v) := by
  have hLp : MemLp id (n : ℝ≥0∞) (gaussianReal 0 v) := by
    simpa only [ENNReal.coe_natCast] using memLp_id_gaussianReal (μ := 0) (v := v) (n : ℝ≥0)
  apply (integrable_norm_iff (measurable_id.pow_const n).aestronglyMeasurable).mp
  simpa only [norm_pow, id_eq] using hLp.integrable_norm_pow'

/-- Exact binomial expansion of a shifted centered Gaussian moment. -/
theorem integral_gaussianReal_shift_pow (a : ℝ) (v : ℝ≥0) (n : ℕ) :
    (∫ z, (a + z) ^ n ∂gaussianReal 0 v) =
      ∑ j ∈ Finset.range (n + 1), a ^ j * centeredGaussianMoment v (n - j) * n.choose j := by
  simp_rw [add_pow a]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    have he (z : ℝ) : a ^ j * z ^ (n - j) * (n.choose j : ℝ) =
        (a ^ j * n.choose j) * z ^ (n - j) := by ring
    simp_rw [he]
    rw [integral_const_mul, integral_gaussianReal_centered_pow]
    ring
  · intro j _
    exact ((integrable_gaussianReal_centered_pow v (n - j)).const_mul (a ^ j)).mul_const _

/-- Exact Gaussian twelfth-moment polynomial in the squared incoming value
and the conditional variance. -/
def gaussianTwelfthPolynomial (x v : ℝ) : ℝ :=
  x ^ 6 + 66 * (x ^ 5 * v) + 1485 * (x ^ 4 * v ^ 2) +
    13860 * (x ^ 3 * v ^ 3) + 51975 * (x ^ 2 * v ^ 4) +
    62370 * (x * v ^ 5) + 10395 * v ^ 6

theorem integral_gaussianReal_shift_twelfth (a : ℝ) (v : ℝ≥0) :
    (∫ z, (a + z) ^ 12 ∂gaussianReal 0 v) = gaussianTwelfthPolynomial (a ^ 2) v := by
  rw [integral_gaussianReal_shift_pow]
  norm_num [Finset.sum_range_succ, centeredGaussianMoment, gaussianTwelfthPolynomial, Nat.choose]
  ring

end SBM
