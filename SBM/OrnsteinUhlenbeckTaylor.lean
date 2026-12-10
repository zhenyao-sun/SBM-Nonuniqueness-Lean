import SBM.OrnsteinUhlenbeckMarkovBounds
import Mathlib.Analysis.Calculus.Taylor

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Nat

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

/-- The standard Gaussian first moment in the reference normalization. -/
theorem integral_id_pointSourceStandardGaussian :
    (∫ z, z ∂pointSourceStandardGaussian) = 0 :=
  integral_id_gaussianReal

/-- The standard Gaussian second moment in the reference normalization. -/
theorem integral_sq_pointSourceStandardGaussian :
    (∫ z : ℝ, z ^ 2 ∂pointSourceStandardGaussian) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable] at h
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one, pointSourceStandardGaussian] using h

theorem integrable_abs_pow_pointSourceStandardGaussian (n : ℕ) :
    Integrable (fun z : ℝ => |z| ^ n) pointSourceStandardGaussian := by
  cases n with
  | zero => simp
  | succ n =>
    have h : MemLp (fun z : ℝ => z) (n + 1 : ℕ) pointSourceStandardGaussian := by
      exact memLp_id_gaussianReal' _ (by simp)
    simpa only [Real.norm_eq_abs] using h.integrable_norm_pow (Nat.succ_ne_zero n)

theorem memLp_abs_pow_pointSourceStandardGaussian (n : ℕ) :
    MemLp (fun z : ℝ => |z| ^ n) 2 pointSourceStandardGaussian := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  simpa only [pow_mul] using integrable_abs_pow_pointSourceStandardGaussian (n * 2)

/-- Global second-order Taylor estimate with a bounded third derivative.
The affine reparametrization allows increments of either sign. -/
theorem abs_taylor_two_le_of_third_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {M : ℝ} (hM : ∀ z, |iteratedDeriv 3 f z| ≤ M) (x d : ℝ) :
    |f (x + d) - (f x + d * deriv f x + d ^ 2 * iteratedDeriv 2 f x / 2)| ≤
      (M / 6) * |d| ^ 3 := by
  let g : ℝ → ℝ := fun r => f (x + r)
  let w : ℝ → ℝ := fun r => g (d * r)
  have hg : ContDiff ℝ 3 g := hf.comp (by fun_prop)
  have hw : ContDiff ℝ 3 w := hg.comp (by fun_prop)
  have hDer (n : ℕ) (hn : n ≤ 3) (r : ℝ) :
      iteratedDeriv n w r = d ^ n * iteratedDeriv n f (x + d * r) := by
    have hng : ContDiff ℝ n g := hg.of_le (by exact_mod_cast hn)
    change iteratedDeriv n (fun r => g (d * r)) r = _
    rw [iteratedDeriv_comp_const_mul hng d]
    exact congrArg (fun a : ℝ => d ^ n * a) (congrFun (iteratedDeriv_comp_const_add n f x) (d * r))
  obtain ⟨r, _, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 2) (show (0 : ℝ) < 1 by norm_num) hw.contDiffOn
  have hwithin (n : ℕ) (hn : n ≤ 3) :
      iteratedDerivWithin n w (Icc (0 : ℝ) 1) 0 = iteratedDeriv n w 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      (hw.contDiffAt.of_le (by exact_mod_cast hn)) ⟨le_rfl, zero_le_one⟩
  have hTaylor : taylorWithinEval w 2 (Icc (0 : ℝ) 1) 0 1 =
      f x + d * deriv f x + d ^ 2 * iteratedDeriv 2 f x / 2 := by
    rw [taylorWithinEval_succ w 1, taylorWithinEval_succ w 0, taylor_within_zero_eval]
    rw [hwithin 1 (by decide), hwithin 2 (by decide), hDer 1 (by decide), hDer 2 (by decide)]
    simp only [w, g, mul_zero, add_zero, iteratedDeriv_one, smul_eq_mul]
    norm_num
    ring
  rw [hTaylor] at h
  have hr : f (x + d) - (f x + d * deriv f x + d ^ 2 * iteratedDeriv 2 f x / 2) =
      d ^ 3 * iteratedDeriv 3 f (x + d * r) / 6 := by
    rw [hDer 3 (by decide)] at h
    simpa [w, g] using h
  rw [hr, abs_div, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  calc
    _ ≤ |d| ^ 3 * M / 6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM _) (by positivity)) (by norm_num)
    _ = _ := by ring

/-- First and second moments of the displacement of a free OU transition
relative to its starting point. -/
theorem integral_ouTransition_displacement {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, y - x ∂ouTransitionMeasure t x) = (ouMean t - 1) * x ∧
      (∫ y, (y - x) ^ 2 ∂ouTransitionMeasure t x) =
        ((ouMean t - 1) * x) ^ 2 + ouVariance t := by
  have hp := ouVariance_pos ht
  let v := Real.toNNReal (ouVariance t)
  let m := ouMean t * x
  have hmLp₂ : MemLp (fun y : ℝ => y) 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  have hi : Integrable (fun y => y) (gaussianReal m v) := hmLp₂.integrable (by norm_num)
  have hic : Integrable (fun y => y - m) (gaussianReal m v) := hi.sub (integrable_const _)
  have hec : (∫ y, y - m ∂gaussianReal m v) = 0 := by
    rw [integral_sub hi (integrable_const _), integral_id_gaussianReal, integral_const,
      measureReal_univ_eq_one, one_smul, sub_self]
  have hvari := variance_fun_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable, integral_id_gaussianReal] at hvari
  have hiSq : Integrable (fun y => (y - m) ^ 2) (gaussianReal m v) :=
    (hmLp₂.sub (memLp_const m)).integrable_sq
  have hterm (y : ℝ) : (y - x) ^ 2 = (y - m) ^ 2 + (2 * (m - x)) * (y - m) + (m - x) ^ 2 := by ring
  change _ = _ ∧ (∫ y, (y - x) ^ 2 ∂gaussianReal m v) = _
  constructor
  · change (∫ y, y - x ∂gaussianReal m v) = _
    rw [integral_sub hi (integrable_const _), integral_id_gaussianReal, integral_const,
      measureReal_univ_eq_one, one_smul]
    dsimp [m]
    ring
  · rw [integral_congr_ae (ae_of_all _ hterm)]
    have hmid : Integrable (fun y => (y - m) ^ 2 + 2 * (m - x) * (y - m))
        (gaussianReal m v) := hiSq.add (hic.const_mul _)
    rw [integral_add hmid (integrable_const _), integral_add hiSq (hic.const_mul _),
      integral_const_mul, hec, mul_zero, add_zero, hvari, integral_const, measureReal_univ_eq_one, one_smul]
    dsimp [m, v]
    rw [max_eq_left hp.le]
    ring

end SBM
