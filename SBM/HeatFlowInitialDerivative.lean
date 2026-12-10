import SBM.InfinitePointSourceSpatialRegularity
import SBM.OrnsteinUhlenbeckTaylor

open MeasureTheory Filter Set
open scoped Topology

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- A heat step acts by adding a standard Gaussian scaled by the square
root of the step size. -/
theorem heatFlow_eq_standardGaussian (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatFlow f t x = ∫ z, f (Real.sqrt t * z + x) ∂pointSourceStandardGaussian := by
  let a := Real.sqrt t
  have ha : 0 < a := Real.sqrt_pos.mpr ht
  have ha₂ : a ^ 2 = t := Real.sq_sqrt ht.le
  rw [heatFlow_eq_integral_shift f ht, integral_pointSourceStandardGaussian]
  let g : ℝ → ℝ := fun z => heatKernel t z * f (z + x)
  change (∫ z, g z) = ∫ z, heatKernel 1 z * f (a * z + x)
  have he (z : ℝ) : heatKernel 1 z * f (a * z + x) = a * g (a * z) := by
    dsimp only [g]
    have h := heatKernel_sq_scale (a := a) ha zero_lt_one z
    rw [one_mul, ha₂] at h
    rw [h, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left g, abs_of_pos (inv_pos.mpr ha),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

private noncomputable def gaussianAffineWeighted (w f : ℝ → ℝ) (x s : ℝ) : ℝ :=
  ∫ z, w z * f (s * z + x) ∂pointSourceStandardGaussian

private theorem continuous_gaussianAffineWeighted {w f : ℝ → ℝ}
    (hw : Integrable w pointSourceStandardGaussian) (hf : Continuous f) {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) (x : ℝ) : Continuous (gaussianAffineWeighted w f x) := by
  rw [continuous_iff_continuousAt]
  intro s
  unfold ContinuousAt gaussianAffineWeighted
  apply tendsto_integral_filter_of_dominated_convergence (fun z => |w z| * B)
  · exact Eventually.of_forall fun r =>
      hw.aestronglyMeasurable.mul
        (hf.comp (show Continuous (fun z : ℝ => r * z + x) by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun r => ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  · exact hw.abs.mul_const B
  · exact ae_of_all _ fun z =>
      ((hf.comp (show Continuous (fun r : ℝ => r * z + x) by fun_prop)).tendsto s).const_mul _

private theorem hasDerivAt_gaussianAffineWeighted {w f f' : ℝ → ℝ}
    (hw : Integrable w pointSourceStandardGaussian)
    (hwz : Integrable (fun z => w z * z) pointSourceStandardGaussian)
    (hf : Continuous f) (hf' : Continuous f') (hd : ∀ y, HasDerivAt f (f' y) y)
    {B D : ℝ} (hB : ∀ y, |f y| ≤ B) (hD : ∀ y, |f' y| ≤ D) (x s : ℝ) :
    HasDerivAt (gaussianAffineWeighted w f x)
      (gaussianAffineWeighted (fun z => w z * z) f' x s) s := by
  have hm (r : ℝ) : AEStronglyMeasurable (fun z => w z * f (r * z + x)) pointSourceStandardGaussian :=
    hw.aestronglyMeasurable.mul
      (hf.comp (show Continuous (fun z : ℝ => r * z + x) by fun_prop)).aestronglyMeasurable
  have hi : Integrable (fun z => w z * f (s * z + x)) pointSourceStandardGaussian :=
    (hw.abs.mul_const B).mono' (hm s) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r z => w z * f (r * z + x)) (F' := fun r z => (w z * z) * f' (r * z + x))
    (bound := fun z => |w z * z| * D)
    (show (0 : ℝ) < 1 by norm_num) (Eventually.of_forall hm) hi
    (hwz.aestronglyMeasurable.mul
      (hf'.comp (show Continuous (fun z : ℝ => s * z + x) by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun z r _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _))
    (hwz.abs.mul_const D)
    (ae_of_all _ fun z r _ => by
      have h := (hd (r * z + x)).comp r (((hasDerivAt_id r).mul_const z).add_const x)
      convert h.const_mul (w z) using 1
      simp only [one_mul]
      ring)).2

/-- On bounded twice continuously differentiable data with bounded first
and second derivatives, the right heat derivative at time zero is one half
of the second spatial derivative. -/
theorem tendsto_heatFlow_initialDerivative {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {B D E : ℝ} (hB : ∀ y, |f y| ≤ B) (hD : ∀ y, |deriv f y| ≤ D)
    (hE : ∀ y, |deriv (deriv f) y| ≤ E) (x : ℝ) :
    Tendsto (fun t : ℝ => (heatFlow f t x - f x) / t) (𝓝[>] 0)
      (𝓝 (deriv (deriv f) x / 2)) := by
  let K := gaussianAffineWeighted (fun _ => 1) f x
  let K₁ := gaussianAffineWeighted id (deriv f) x
  let K₂ := gaussianAffineWeighted (fun z => z ^ 2) (deriv (deriv f)) x
  have hid : Integrable (id : ℝ → ℝ) pointSourceStandardGaussian := by
    refine (integrable_abs_pow_pointSourceStandardGaussian 1).mono' measurable_id.aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by simp [Real.norm_eq_abs]
  have hsq : Integrable (fun z : ℝ => z ^ 2) pointSourceStandardGaussian := by
    simpa only [sq_abs] using integrable_abs_pow_pointSourceStandardGaussian 2
  have hf₁ : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hf₂ : Continuous (deriv (deriv f)) := (contDiff_one_iff_deriv.mp hf₁).2
  have hder₁ (s : ℝ) : HasDerivAt K (K₁ s) s := by
    have h := hasDerivAt_gaussianAffineWeighted (integrable_const (1 : ℝ))
      (show Integrable (fun z : ℝ => 1 * z) pointSourceStandardGaussian by simpa using hid)
      hf.continuous hf₁.continuous
      (fun y => (hf.differentiable (by norm_num) y).hasDerivAt) hB hD x s
    simpa only [K, K₁, one_mul, id_eq] using h
  have hder₂ (s : ℝ) : HasDerivAt K₁ (K₂ s) s := by
    have h := hasDerivAt_gaussianAffineWeighted hid
      (show Integrable (fun z => id z * z) pointSourceStandardGaussian by simpa [pow_two] using hsq)
      hf₁.continuous hf₂ (fun y => (hf₁.differentiable (by norm_num) y).hasDerivAt) hD hE x s
    simpa only [K₁, K₂, id_eq, pow_two] using h
  have hK₁ : deriv K = K₁ := funext fun s => (hder₁ s).deriv
  have hK₂ : deriv K₁ = K₂ := funext fun s => (hder₂ s).deriv
  have hK : ContDiff ℝ 2 K := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun s => (hder₁ s).differentiableAt, by norm_num, ?_⟩
    rw [hK₁]
    refine contDiff_one_iff_deriv.mpr ⟨fun s => (hder₂ s).differentiableAt, ?_⟩
    rw [hK₂]
    exact continuous_gaussianAffineWeighted hsq hf₂ hE x
  have hval : K 0 = f x := by simp [K, gaussianAffineWeighted, integral_const]
  have hlin : K₁ 0 = 0 := by
    simp only [K₁, gaussianAffineWeighted, zero_mul, zero_add, id_eq, integral_mul_const,
      integral_id_pointSourceStandardGaussian, zero_mul]
  have hquad : K₂ 0 = deriv (deriv f) x := by
    simp only [K₂, gaussianAffineWeighted, zero_mul, zero_add, integral_mul_const,
      integral_sq_pointSourceStandardGaussian, one_mul]
  have hTaylor (s : ℝ) : taylorWithinEval K 2 univ 0 s =
      f x + s ^ 2 * deriv (deriv f) x / 2 := by
    rw [taylorWithinEval_succ K 1, taylorWithinEval_succ K 0, taylor_within_zero_eval]
    simp only [iteratedDerivWithin_univ, iteratedDeriv_succ,
      iteratedDeriv_zero, hK₁, hK₂, hval, hlin, hquad, smul_eq_mul]
    norm_num
    ring
  have hr := Real.taylor_tendsto (x₀ := (0 : ℝ)) (n := 2) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ 0) hK.contDiffOn
  simp only [hTaylor, nhdsWithin_univ, sub_zero] at hr
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (hr.comp hsqrt).add_const (deriv (deriv f) x / 2)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  change (K (Real.sqrt t) - (f x + (Real.sqrt t) ^ 2 * deriv (deriv f) x / 2)) /
      (Real.sqrt t) ^ 2 + deriv (deriv f) x / 2 = _
  rw [Real.sq_sqrt ht₀.le, heatFlow_eq_standardGaussian f ht₀]
  have hval' : K (Real.sqrt t) = ∫ z, f (Real.sqrt t * z + x) ∂pointSourceStandardGaussian := by
    simp only [K, gaussianAffineWeighted, one_mul]
  rw [← hval']
  field_simp
  ring

end SBM
