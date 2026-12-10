import SBM.OrnsteinUhlenbeckOperatorSemigroup

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

/-- The Gaussian transition law for a positive OU lag. -/
noncomputable def ouTransitionMeasure (t x : ℝ) : Measure ℝ :=
  gaussianReal (ouMean t * x) (Real.toNNReal (ouVariance t))

instance (t x : ℝ) : IsProbabilityMeasure (ouTransitionMeasure t x) :=
  inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))

theorem ouTransitionMeasure_eq_map {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ouTransitionMeasure t x = Measure.map (fun z => Real.sqrt (ouVariance t) * z + ouMean t * x)
      pointSourceStandardGaussian := by
  let a := Real.sqrt (ouVariance t)
  let b := ouMean t * x
  have hv := ouVariance_pos ht
  have hmap : Measure.map (fun z : ℝ => a * z) pointSourceStandardGaussian =
      gaussianReal 0 (Real.toNNReal (ouVariance t)) := by
    rw [pointSourceStandardGaussian, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    rw [Real.toNNReal_of_nonneg hv.le]
    exact Real.sq_sqrt hv.le
  have hm : Measurable (fun z : ℝ => a * z) := measurable_id.const_mul _
  have hm' : Measurable (fun z : ℝ => z + b) := measurable_id.add_const _
  change gaussianReal b (Real.toNNReal (ouVariance t)) = _
  rw [← zero_add b, ← gaussianReal_map_add_const b, ← hmap, Measure.map_map hm' hm]
  rfl

theorem ouTransitionMeasure_eq_withDensity {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ouTransitionMeasure t x = pointSourceStandardGaussian.withDensity
      (fun y => ENNReal.ofReal (freeOUReferenceKernel t x y)) := by
  have hv := ouVariance_pos ht
  have hval : Real.toNNReal (ouVariance t) = ⟨ouVariance t, hv.le⟩ :=
    Real.toNNReal_of_nonneg hv.le
  have hn : Real.toNNReal (ouVariance t) ≠ 0 := by
    intro h
    exact hv.ne' (by simpa only [Real.coe_toNNReal _ hv.le] using congrArg (fun z : ℝ≥0 => (z : ℝ)) h)
  rw [ouTransitionMeasure, gaussianReal_of_var_ne_zero _ hn, pointSourceStandardGaussian,
    gaussianReal_of_var_ne_zero _ (by norm_num)]
  have harg : Measurable (fun y : ℝ => (t, x, y)) := by fun_prop
  have hk : Measurable (fun y => ENNReal.ofReal (freeOUReferenceKernel t x y)) :=
    (measurable_freeOUReferenceKernel.comp harg).ennreal_ofReal
  rw [← withDensity_mul volume (measurable_gaussianPDF _ _) hk]
  congr 1
  funext y
  have h₁ : gaussianPDFReal 0 1 y = heatKernel 1 y := by
    have h := (heatKernel_sub_eq_gaussianPDFReal zero_lt_one 0 y).symm
    simpa only [zero_sub, heatKernel_neg] using h
  have h₂ : gaussianPDFReal (ouMean t * x) (Real.toNNReal (ouVariance t)) y =
      ouDensity t x y := by
    have h := (heatKernel_sub_eq_gaussianPDFReal hv (ouMean t * x) y).symm
    rw [show ouMean t * x - y = -(y - ouMean t * x) by ring, heatKernel_neg] at h
    simpa only [hval, ouDensity] using h
  simp only [gaussianPDF, Pi.mul_apply, h₁, h₂, freeOUReferenceKernel_eq_density,
    ← ENNReal.ofReal_mul (heatKernel_nonneg _ _)]
  congr 1
  field_simp [(heatKernel_pos zero_lt_one y).ne']

theorem integral_ouTransitionMeasure {t : ℝ} (ht : 0 < t) (x : ℝ) (f : ℝ → ℝ) :
    (∫ y, f y ∂ouTransitionMeasure t x) =
      ∫ y, freeOUReferenceKernel t x y * f y ∂pointSourceStandardGaussian := by
  have harg : Measurable (fun y : ℝ => (t, x, y)) := by fun_prop
  have hk : Measurable (fun y => ENNReal.ofReal (freeOUReferenceKernel t x y)) :=
    (measurable_freeOUReferenceKernel.comp harg).ennreal_ofReal
  rw [ouTransitionMeasure_eq_withDensity ht x,
    integral_withDensity_eq_integral_toReal_smul hk (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (freeOUReferenceKernel_pos ht x _).le, smul_eq_mul]

theorem integral_freeOUReferenceKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, freeOUReferenceKernel t x y ∂pointSourceStandardGaussian) = 1 := by
  simpa only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul, mul_one] using
    (integral_ouTransitionMeasure ht x (fun _ => (1 : ℝ))).symm

theorem integrable_freeOUReferenceKernel_mul_right {t : ℝ} (ht : 0 < t) (x : ℝ)
    {f : ℝ → ℝ} (hf : Integrable f pointSourceStandardGaussian) :
    Integrable (fun y => freeOUReferenceKernel t x y * f y) pointSourceStandardGaussian := by
  let C := heatKernel (ouVariance t) 0 / heatKernel 1 |x|
  have hm : Measurable (fun y => freeOUReferenceKernel t x y) := by
    have harg : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
    exact ((continuous_freeOUReferenceKernel ht).comp harg).measurable
  refine (hf.norm.const_mul C).mono' (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (freeOUReferenceKernel_pos ht x y).le]
  exact mul_le_mul_of_nonneg_right (freeOUReferenceKernel_le_compact_start ht le_rfl y) (norm_nonneg _)

theorem integrable_ouTransitionMeasure {t : ℝ} (ht : 0 < t) (x : ℝ)
    {f : ℝ → ℝ} (hf : Integrable f pointSourceStandardGaussian) :
    Integrable f (ouTransitionMeasure t x) := by
  have harg : Measurable (fun y : ℝ => (t, x, y)) := by fun_prop
  have hk : Measurable (fun y => ENNReal.ofReal (freeOUReferenceKernel t x y)) :=
    (measurable_freeOUReferenceKernel.comp harg).ennreal_ofReal
  rw [ouTransitionMeasure_eq_withDensity ht x,
    integrable_withDensity_iff_integrable_smul' hk (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (freeOUReferenceKernel_pos ht x _).le, smul_eq_mul] using
    integrable_freeOUReferenceKernel_mul_right ht x hf

/-- Invariance of the standard Gaussian for the free transitions, in a
form that also records integrability of the kernel product. -/
theorem ouTransition_integral_invariant {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : Integrable f pointSourceStandardGaussian) (hm : Measurable f) :
    Integrable (fun p : ℝ × ℝ => freeOUReferenceKernel t p.1 p.2 * f p.2)
        (pointSourceStandardGaussian.prod pointSourceStandardGaussian) ∧
      (∫ x, ∫ y, freeOUReferenceKernel t x y * f y ∂pointSourceStandardGaussian
        ∂pointSourceStandardGaussian) = ∫ y, f y ∂pointSourceStandardGaussian := by
  have harg : Measurable (fun p : ℝ × ℝ => (t, p.1, p.2)) := by fun_prop
  have hMeas : Measurable (fun p : ℝ × ℝ => freeOUReferenceKernel t p.1 p.2 * f p.2) :=
    (measurable_freeOUReferenceKernel.comp harg).mul (hm.comp measurable_snd)
  have hi (y : ℝ) : Integrable (fun x => freeOUReferenceKernel t x y * f y)
      pointSourceStandardGaussian := by
    simp_rw [freeOUReferenceKernel_symm ht _ y]
    exact (integrable_freeOUReferenceKernel_mul_right ht y (integrable_const _))
  have hnorm (y : ℝ) :
      (∫ x, ‖freeOUReferenceKernel t x y * f y‖ ∂pointSourceStandardGaussian) = ‖f y‖ := by
    simp_rw [norm_mul, Real.norm_of_nonneg (freeOUReferenceKernel_pos ht _ y).le,
      freeOUReferenceKernel_symm ht _ y, integral_mul_const, integral_freeOUReferenceKernel ht y,
      one_mul]
  have hProd := (integrable_prod_iff' hMeas.aestronglyMeasurable).mpr
    ⟨ae_of_all _ hi, by simpa only [hnorm] using hf.norm⟩
  refine ⟨hProd, ?_⟩
  rw [integral_integral_swap hProd]
  simp_rw [freeOUReferenceKernel_symm ht _ _, integral_mul_const, integral_freeOUReferenceKernel ht,
    one_mul]

/-- Squaring the free average does not increase the average of the square. -/
theorem ouTransition_jensen_sq {t : ℝ} (ht : 0 < t) (x : ℝ)
    {f : ℝ → ℝ} (hf : MemLp f 2 pointSourceStandardGaussian) :
    (∫ y, freeOUReferenceKernel t x y * f y ∂pointSourceStandardGaussian) ^ 2 ≤
      ∫ y, freeOUReferenceKernel t x y * f y ^ 2 ∂pointSourceStandardGaussian := by
  let μ := ouTransitionMeasure t x
  let c := ∫ y, f y ∂μ
  have hSq : Integrable (fun y => f y ^ 2) μ := integrable_ouTransitionMeasure ht x hf.integrable_sq
  have hI : Integrable f μ := integrable_ouTransitionMeasure ht x (hf.integrable (by norm_num))
  have he (y : ℝ) : (f y - c) ^ 2 = f y ^ 2 - (2 * c) * f y + c ^ 2 := by ring
  have h := integral_nonneg (μ := μ) (fun y => sq_nonneg (f y - c))
  simp_rw [he] at h
  have hSub : Integrable (fun y => f y ^ 2 - 2 * c * f y) μ := hSq.sub (hI.const_mul _)
  rw [integral_add hSub (integrable_const _),
    integral_sub hSq (hI.const_mul _), integral_const_mul, integral_const,
    measureReal_univ_eq_one, one_smul] at h
  simp_rw [← integral_ouTransitionMeasure ht x]
  change c ^ 2 ≤ _
  change 0 ≤ (∫ y, f y ^ 2 ∂μ) - 2 * c * c + c ^ 2 at h
  linarith

/-- A pointwise free-kernel domination implies the corresponding bound in
Gaussian (L^2), by Jensen and stationarity. -/
theorem gaussianL2_norm_le_of_ou_domination {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    {f g : GaussianL2}
    (h : ∀ᵐ x ∂pointSourceStandardGaussian,
      |g x| ≤ c * ∫ y, freeOUReferenceKernel t x y * |f y| ∂pointSourceStandardGaussian) :
    ‖g‖ ≤ c * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [mul_pow, gaussianL2_norm_sq g, gaussianL2_norm_sq f]
  obtain ⟨hProd, hInv⟩ := ouTransition_integral_invariant ht (Lp.memLp f).integrable_sq
    ((Lp.stronglyMeasurable f).measurable.pow_const 2)
  rw [← hInv, ← integral_const_mul]
  apply integral_mono_ae (Lp.memLp g).integrable_sq (hProd.integral_prod_left.const_mul _)
  filter_upwards [h] with x hx
  have ha := pow_le_pow_left₀ (abs_nonneg (g x)) hx 2
  rw [sq_abs, mul_pow] at ha
  have hj := ouTransition_jensen_sq ht x (f := fun y => |f y|) (Lp.memLp f).abs
  simp_rw [sq_abs] at hj
  exact ha.trans (mul_le_mul_of_nonneg_left hj (sq_nonneg c))

end SBM
