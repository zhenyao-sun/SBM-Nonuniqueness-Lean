import SBM.OrnsteinUhlenbeckEigenvectorResidual
import SBM.PointSourceProfileOUGenerator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.CompMul

open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction NNReal

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private noncomputable def baseBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def cutoffRadius (n : ℕ) : ℝ := (n : ℝ) + 1

private noncomputable def smoothCutoff (n : ℕ) (x : ℝ) : ℝ :=
  baseBump ((cutoffRadius n)⁻¹ * x)

private theorem cutoffRadius_le (n : ℕ) : 1 ≤ cutoffRadius n := by
  dsimp [cutoffRadius]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem cutoffRadius_pos (n : ℕ) : 0 < cutoffRadius n := zero_lt_one.trans_le (cutoffRadius_le n)

private theorem smoothCutoff_contDiff (n : ℕ) : ContDiff ℝ ∞ (smoothCutoff n) :=
  baseBump.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem smoothCutoff_hasCompactSupport (n : ℕ) : HasCompactSupport (smoothCutoff n) := by
  change HasCompactSupport (fun x : ℝ => baseBump ((cutoffRadius n)⁻¹ • x))
  exact baseBump.hasCompactSupport.comp_smul (inv_ne_zero (cutoffRadius_pos n).ne')

private theorem eventually_smoothCutoff_at (x : ℝ) :
    ∀ᶠ n in atTop, smoothCutoff n x = 1 ∧
      deriv (smoothCutoff n) x = 0 ∧ deriv (deriv (smoothCutoff n)) x = 0 := by
  obtain ⟨m, hm⟩ := exists_nat_gt |x|
  refine (eventually_ge_atTop m).mono fun n hn => ?_
  have hr : |x| < cutoffRadius n := by
    have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [cutoffRadius]
    linarith
  have hx : (cutoffRadius n)⁻¹ * x ∈ Metric.ball (0 : ℝ) baseBump.rIn := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_inv,
      abs_of_pos (cutoffRadius_pos n), ← div_eq_inv_mul]
    exact (div_lt_one (cutoffRadius_pos n)).mpr hr
  have hnear : smoothCutoff n =ᶠ[𝓝 x] (fun _ => 1) :=
    (baseBump.eventuallyEq_one_of_mem_ball hx).comp_tendsto
      ((continuous_const.mul continuous_id).tendsto x)
  exact ⟨hnear.eq_of_nhds, by simpa using hnear.deriv_eq,
    by simpa using hnear.deriv.deriv_eq⟩

set_option maxHeartbeats 800000 in
private theorem smoothCutoff_derivative_bounds :
    ∃ C ≥ (0 : ℝ), ∀ n x, |deriv (smoothCutoff n) x| ≤ C ∧
      |deriv (deriv (smoothCutoff n)) x - x * deriv (smoothCutoff n) x| ≤ 2 * C := by
  let b : ℝ → ℝ := baseBump
  have hb : ContDiff ℝ ∞ b := baseBump.contDiff
  have hb₁ := (contDiff_infty_iff_deriv.mp hb).2
  have hb₂ := (contDiff_infty_iff_deriv.mp hb₁).2
  have hcb : HasCompactSupport b := baseBump.hasCompactSupport
  let p := ofCompactSupport (deriv b) hb₁.continuous hcb.deriv
  let q := ofCompactSupport (deriv (deriv b)) hb₂.continuous hcb.deriv.deriv
  let r := ofCompactSupport (fun y => y * deriv b y)
    (continuous_id.mul hb₁.continuous) (hcb.deriv.mul_left (f := id))
  let C := ‖p‖ + ‖q‖ + ‖r‖
  refine ⟨C, by positivity, fun n x => ?_⟩
  let a := (cutoffRadius n)⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (cutoffRadius_pos n).le
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ (cutoffRadius_le n)
  have h₁ (y : ℝ) : deriv (smoothCutoff n) y = a * deriv b (a * y) := by
    change deriv (fun z => b (a * z)) y = _
    exact deriv_comp_mul_left a b y
  have h₂ : deriv (deriv (smoothCutoff n)) x = a ^ 2 * deriv (deriv b) (a * x) := by
    rw [show deriv (smoothCutoff n) = (fun y => a * deriv b (a * y)) from funext h₁,
      deriv_const_mul]
    · rw [deriv_comp_mul_left, smul_eq_mul]
      ring
    · exact (hb₁.differentiable (by simp)).differentiableAt.comp x
        ((differentiableAt_id (x := x)).const_mul _)
  have hp : |deriv b (a * x)| ≤ ‖p‖ := p.norm_coe_le_norm _
  have hq : |deriv (deriv b) (a * x)| ≤ ‖q‖ := q.norm_coe_le_norm _
  have hr : |(a * x) * deriv b (a * x)| ≤ ‖r‖ := r.norm_coe_le_norm _
  have hc₁ : |deriv (smoothCutoff n) x| ≤ ‖p‖ := by
    rw [h₁, abs_mul, abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha₁).trans hp
  have hc₂ : |deriv (deriv (smoothCutoff n)) x| ≤ ‖q‖ := by
    rw [h₂, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha ha₁)).trans hq
  have hc₃ : |x * deriv (smoothCutoff n) x| ≤ ‖r‖ := by
    rw [h₁, ← mul_assoc, mul_comm x]
    exact hr
  refine ⟨hc₁.trans (by dsimp [C]; linarith [norm_nonneg q, norm_nonneg r]), ?_⟩
  exact (abs_sub _ _).trans ((add_le_add hc₂ hc₃).trans
    (by dsimp [C]; linarith [norm_nonneg p, norm_nonneg q, norm_nonneg r]))

private theorem tendsto_gaussianL2_zero_of_pointwise_bound
    {u : ℕ → GaussianL2} {v : ℕ → ℝ → ℝ} {W : ℝ → ℝ}
    (hu : ∀ n, ⇑(u n) =ᵐ[pointSourceStandardGaussian] v n)
    (hdom : Integrable W pointSourceStandardGaussian)
    (hbound : ∀ n x, (v n x) ^ 2 ≤ W x)
    (hzero : ∀ x, ∀ᶠ n in atTop, v n x = 0) :
    Tendsto u atTop (𝓝 0) := by
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ := pointSourceStandardGaussian) (F := fun n x => (v n x) ^ 2) (f := fun _ => (0 : ℝ)) W
    (Eventually.of_forall fun n => (((Lp.stronglyMeasurable (u n)).measurable.pow_const 2).aestronglyMeasurable).congr ((hu n).pow_const 2))
    (Eventually.of_forall fun n => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbound n x) hdom
    (ae_of_all _ fun x => tendsto_const_nhds.congr' ((hzero x).mono fun n hn => by simp [hn]))
  rw [integral_zero] at hi
  have he (n : ℕ) : (∫ x, v n x ^ 2 ∂pointSourceStandardGaussian) = ‖u n‖ ^ 2 := by
    rw [gaussianL2_norm_sq]
    exact integral_congr_ae ((hu n).pow_const 2).symm
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hi
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_zero, he, Real.sqrt_sq (norm_nonneg _)] using h

/-- A smooth relative profile with Gaussian L² value and first derivative
that solves the killed differential eigenfunction equation also solves the
semigroup eigenfunction equation. Smooth compactly supported cutoffs
converge in Gaussian L² together with their generator residuals. -/
theorem ouKilledL2Semigroup_eigenvector_of_smooth_profile {F v : ℝ → ℝ}
    (hF : Continuous F) {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B)
    (hv : ContDiff ℝ ∞ v) (hv₂ : MemLp v 2 pointSourceStandardGaussian)
    (hv'₂ : MemLp (deriv v) 2 pointSourceStandardGaussian)
    {ell : ℝ} (he : 0 ≤ ell)
    (hODE : ∀ x, ouFreeDifferential v x - F x * v x = -ell * v x)
    (t : ℝ≥0) :
    ouKilledL2Semigroup hF.measurable hFB t (hv₂.toLp v) =
      Real.exp (-ell * (t : ℝ)) • hv₂.toLp v := by
  let w (n : ℕ) (x : ℝ) := smoothCutoff n x * v x
  have hw (n : ℕ) : ContDiff ℝ ∞ (w n) := (smoothCutoff_contDiff n).mul hv
  have hwSupp (n : ℕ) : HasCompactSupport (w n) := (smoothCutoff_hasCompactSupport n).mul_right
  let f (n : ℕ) := ofCompactSupport (w n) (hw n).continuous (hwSupp n)
  let V := hv₂.toLp v
  let W (n : ℕ) := ouBoundedToLp (f n)
  have hW (n : ℕ) : ⇑(W n) =ᵐ[pointSourceStandardGaussian] w n :=
    BoundedContinuousFunction.coeFn_toLp 2 pointSourceStandardGaussian ℝ (f n)
  have hWV : Tendsto W atTop (𝓝 V) := by
    apply tendsto_sub_nhds_zero_iff.mp
    refine tendsto_gaussianL2_zero_of_pointwise_bound
      (v := fun n x => (smoothCutoff n x - 1) * v x)
      (fun n => ?_) hv₂.integrable_sq (fun n x => ?_) (fun x => ?_)
    · filter_upwards [Lp.coeFn_sub (W n) V, hW n, hv₂.coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁, Pi.sub_apply, h₂, show V x = v x from h₃]
      dsimp [w]
      ring
    · rw [mul_pow]
      have hc : |smoothCutoff n x - 1| ≤ 1 := by
        have h0 : 0 ≤ smoothCutoff n x := baseBump.nonneg
        have h1 : smoothCutoff n x ≤ 1 := baseBump.le_one
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sq_abs (smoothCutoff n x - 1)]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hc)
    · exact (eventually_smoothCutoff_at x).mono fun n hn => by simp [hn.1]
  choose hg hgen using fun n =>
    tendsto_ouKilledL2_generator_compactSupport hF hFB (f n)
      (contDiff_infty.mp (hw n) 3) (hwSupp n)
  let op (n : ℕ) (x : ℝ) := ouFreeDifferential (w n) x - F x * w n x
  let G (n : ℕ) := (hg n).toLp (op n)
  let R (n : ℕ) := G n + ell • W n
  let err (n : ℕ) (x : ℝ) := deriv (smoothCutoff n) x * deriv v x +
    (deriv (deriv (smoothCutoff n)) x - x * deriv (smoothCutoff n) x) / 2 * v x
  have h_err (n : ℕ) (x : ℝ) : op n x + ell * w n x = err n x := by
    have hc := smoothCutoff_contDiff n
    have hd := hv.differentiable (by simp)
    have hd' := ((contDiff_infty_iff_deriv.mp hv).2).differentiable (by simp)
    have hdc := hc.differentiable (by simp)
    have hdc' := ((contDiff_infty_iff_deriv.mp hc).2).differentiable (by simp)
    have h₁ : deriv (w n) = fun y => deriv (smoothCutoff n) y * v y +
        smoothCutoff n y * deriv v y := by
      funext y
      exact ((hdc y).hasDerivAt.mul (hd y).hasDerivAt).deriv
    have h₂ := (((hdc' x).hasDerivAt.mul (hd x).hasDerivAt).add
      ((hdc x).hasDerivAt.mul (hd' x).hasDerivAt)).deriv
    change deriv (fun y => deriv (smoothCutoff n) y * v y +
      smoothCutoff n y * deriv v y) x = _ at h₂
    have heq := hODE x
    simp only [ouFreeDifferential, iteratedDeriv_succ, iteratedDeriv_zero] at heq
    simp only [op, ouFreeDifferential, iteratedDeriv_succ, iteratedDeriv_zero, h₁, h₂, err]
    dsimp [w]
    linear_combination smoothCutoff n x * heq
  obtain ⟨C, hC, hc⟩ := smoothCutoff_derivative_bounds
  let major (x : ℝ) := C * (|deriv v x| + |v x|)
  have hmajor : MemLp major 2 pointSourceStandardGaussian := (hv'₂.abs.add hv₂.abs).const_mul C
  have hR : Tendsto R atTop (𝓝 0) := by
    refine tendsto_gaussianL2_zero_of_pointwise_bound (v := err)
      (fun n => ?_) hmajor.integrable_sq (fun n x => ?_) (fun x => ?_)
    · filter_upwards [Lp.coeFn_add (G n) (ell • W n), Lp.coeFn_smul ell (W n),
        (hg n).coeFn_toLp, hW n] with x h₁ h₂ h₃ h₄
      rw [show R n x = _ from h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul,
        show G n x = op n x from h₃, h₄, h_err]
    · have h₁ := (hc n x).1
      have h₂ := (hc n x).2
      have hb : |err n x| ≤ major x := by
        dsimp only [err, major]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_add]
        refine add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        linarith
      rw [← sq_abs (err n x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    · exact (eventually_smoothCutoff_at x).mono fun n hn => by simp [err, hn.2.1, hn.2.2]
  let T := ouKilledL2Semigroup hF.measurable hFB t
  let q := Real.exp (-ell * (t : ℝ))
  have hleft : Tendsto (fun n => ‖T (W n) - q • W n‖) atTop (𝓝 ‖T V - q • V‖) :=
    ((T.continuous.continuousAt.tendsto.comp hWV).sub (hWV.const_smul q)).norm
  have hright : Tendsto (fun n => (t : ℝ) * ‖R n‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hR.norm.const_mul (t : ℝ)
  have hle : ‖T V - q • V‖ ≤ 0 := le_of_tendsto_of_tendsto' hleft hright fun n =>
    norm_ouKilledL2Semigroup_eigenvector_residual_le hF.measurable hFB he (hgen n) t
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end SBM
