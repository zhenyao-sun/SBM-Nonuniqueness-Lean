import SBM.OrnsteinUhlenbeckMarkovBounds
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open MeasureTheory Set Filter
open scoped Topology NNReal BoundedContinuousFunction

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- The free Gaussian Hilbert semigroup. -/
noncomputable def ouFreeL2Semigroup : ℝ≥0 → GaussianL2 →L[ℝ] GaussianL2 :=
  ouKilledL2Semigroup (measurable_const (a := (0 : ℝ))) (B := 0)
    (fun _ => ⟨le_rfl, le_rfl⟩)

theorem ouFreeL2Semigroup_apply_ae {t : ℝ≥0} (ht : 0 < (t : ℝ)) (f : GaussianL2) :
    ⇑(ouFreeL2Semigroup t f) =ᵐ[pointSourceStandardGaussian]
      fun x => ∫ y, freeOUReferenceKernel (t : ℝ) x y * f y ∂pointSourceStandardGaussian := by
  unfold ouFreeL2Semigroup
  rw [ouKilledL2Semigroup_of_pos _ _ ht]
  refine (ouKilledL2Operator_apply_ae measurable_const (fun _ => ⟨le_rfl, le_rfl⟩) ht f).mono
    fun x hx => ?_
  have he (y : ℝ) : ouKilledReferenceKernel (fun _ => 0) 0 t x y = freeOUReferenceKernel t x y := by
    obtain ⟨h₀, h₁⟩ := ouKilledReferenceKernel_bounds (measurable_const (a := (0 : ℝ)))
      (fun _ : ℝ => ⟨le_rfl, le_rfl⟩ : ∀ _ : ℝ, (0 : ℝ) ∈ Icc 0 0) ht x y
    exact le_antisymm h₁ (by simpa using h₀)
  simpa only [he] using hx

private theorem gaussianL2_norm_le_of_kernel {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    {K : ℝ → ℝ → ℝ} (hm : ∀ x, Measurable (K x))
    (hb : ∀ x y, |K x y| ≤ c * freeOUReferenceKernel t x y)
    {f g : GaussianL2}
    (h : g =ᵐ[pointSourceStandardGaussian] fun x =>
      ∫ y, K x y * f y ∂pointSourceStandardGaussian) : ‖g‖ ≤ c * ‖f‖ := by
  apply gaussianL2_norm_le_of_ou_domination ht hc
  refine h.mono fun x hx => ?_
  change |g x| ≤ _
  rw [hx]
  calc
    _ ≤ ∫ y, |K x y * f y| ∂pointSourceStandardGaussian := abs_integral_le_integral_abs
    _ ≤ ∫ y, c * (freeOUReferenceKernel t x y * |f y|) ∂pointSourceStandardGaussian := by
      have hi := (integrable_freeOUReferenceKernel_mul_right ht x
        (((Lp.memLp f).integrable (by norm_num)).abs)).const_mul c
      have hp (y : ℝ) : |K x y * f y| ≤ c * (freeOUReferenceKernel t x y * |f y|) := by
        rw [abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb x y) (abs_nonneg _)
      have hh := hi.mono' ((hm x).aestronglyMeasurable.mul (Lp.memLp f).1)
        (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hp y)
      exact integral_mono hh.abs hi hp
    _ = _ := integral_const_mul _ _

/-- The killed Gaussian operators are contractions. -/
theorem norm_ouKilledL2Semigroup_apply_le {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) (t : ℝ≥0) (f : GaussianL2) :
    ‖ouKilledL2Semigroup hF hFB t f‖ ≤ ‖f‖ := by
  rcases eq_or_lt_of_le t.2 with h | ht
  · rw [show t = 0 from Subtype.ext h.symm, ouKilledL2Semigroup_zero, ContinuousLinearMap.id_apply]
  rw [ouKilledL2Semigroup_of_pos hF hFB ht, ← one_mul ‖f‖]
  apply gaussianL2_norm_le_of_kernel ht zero_le_one _ _
    (ouKilledL2Operator_apply_ae hF hFB ht f)
  · intro x
    have hmap : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
    exact ((continuous_ouKilledReferenceKernel hF hFB ht).comp hmap).measurable
  · intro x y
    obtain ⟨hlo, hhi⟩ := ouKilledReferenceKernel_bounds hF hFB ht x y
    rw [abs_of_nonneg ((mul_nonneg (Real.exp_pos _).le (freeOUReferenceKernel_pos ht x y).le).trans hlo),
      one_mul]
    exact hhi

/-- The bounded killing changes the free operator by at most its uniform
short-time survival error in operator norm. -/
theorem norm_ouKilledL2Semigroup_sub_free_apply_le {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) (t : ℝ≥0) (f : GaussianL2) :
    ‖ouKilledL2Semigroup hF hFB t f - ouFreeL2Semigroup t f‖ ≤
      (1 - Real.exp (-(B * t))) * ‖f‖ := by
  rcases eq_or_lt_of_le t.2 with h | ht
  · simp [show t = 0 from Subtype.ext h.symm, ouFreeL2Semigroup]
  let K := ouKilledReferenceKernel F B t
  let P := freeOUReferenceKernel t
  have hK (x : ℝ) : Measurable (K x) := by
    have harg : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
    exact ((continuous_ouKilledReferenceKernel hF hFB ht).comp harg).measurable
  have hP (x : ℝ) : Measurable (P x) := by
    have harg : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
    exact ((continuous_freeOUReferenceKernel ht).comp harg).measurable
  have hb : 0 ≤ B := (hFB 0).1.trans (hFB 0).2
  have hc := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb t.2)))
  rw [ouKilledL2Semigroup_of_pos hF hFB ht]
  refine gaussianL2_norm_le_of_kernel (K := fun x y => K x y - P x y) ht hc
    (fun x => (hK x).sub (hP x)) ?_ ?_
  · intro x y
    obtain ⟨hlo, hhi⟩ := ouKilledReferenceKernel_bounds hF hFB ht x y
    change |K x y - P x y| ≤ _
    rw [abs_of_nonpos (show K x y - P x y ≤ 0 from sub_nonpos.mpr hhi)]
    dsimp only [K, P]
    rw [neg_sub, sub_mul, one_mul]
    exact sub_le_sub_left hlo _
  · filter_upwards [Lp.coeFn_sub (ouKilledL2Operator hF hFB ht f) (ouFreeL2Semigroup t f),
      ouKilledL2Operator_apply_ae hF hFB ht f, ouFreeL2Semigroup_apply_ae ht f] with x hx h₁ h₂
    rw [hx, Pi.sub_apply, h₁, h₂]
    have hI := integral_row_mul (K := K x) (ouKilledReferenceKernel_row_memLp_two hF hFB ht x)
      (Lp.memLp f)
    have hJ := integrable_freeOUReferenceKernel_mul_right ht x ((Lp.memLp f).integrable (by norm_num))
    change (∫ y, K x y * f y ∂pointSourceStandardGaussian) -
      (∫ y, P x y * f y ∂pointSourceStandardGaussian) = _
    rw [← integral_sub hI (show Integrable (fun y => P x y * f y) _ from hJ)]
    exact integral_congr_ae (ae_of_all _ fun _ => by dsimp only [K, P]; ring)
where
  integral_row_mul {K f : ℝ → ℝ} (hK : MemLp K 2 pointSourceStandardGaussian)
      (hf : MemLp f 2 pointSourceStandardGaussian) :
      Integrable (fun y => K y * f y) pointSourceStandardGaussian := hK.integrable_mul hf

/-- A bounded continuous function has pointwise Gaussian average tending
to its value as the lag decreases to zero. -/
theorem tendsto_ouAffineAverage_zero (f : ℝ →ᵇ ℝ) (x : ℝ) :
    Tendsto (fun t : ℝ =>
      ∫ z, f (Real.sqrt (ouVariance t) * z + ouMean t * x) ∂pointSourceStandardGaussian)
      (𝓝 0) (𝓝 (f x)) := by
  have hMean : Continuous ouMean := by unfold ouMean; fun_prop
  have hVar : Continuous ouVariance := by unfold ouVariance; fun_prop
  have h := tendsto_integral_filter_of_norm_le_const
    (μ := pointSourceStandardGaussian) (l := 𝓝 (0 : ℝ))
    (F := fun t z => f (Real.sqrt (ouVariance t) * z + ouMean t * x))
    (f := fun _ => f x)
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at h
  apply h
  · exact Eventually.of_forall fun t => (f.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact ⟨‖f‖, Eventually.of_forall fun t => ae_of_all _ fun z => f.norm_coe_le_norm _⟩
  · exact ae_of_all _ fun z => by
      have hm : Continuous (fun t => Real.sqrt (ouVariance t) * z + ouMean t * x) :=
        ((Real.continuous_sqrt.comp hVar).mul continuous_const).add (hMean.mul continuous_const)
      simpa [ouVariance, ouMean] using (f.continuous.comp hm).tendsto (0 : ℝ)

noncomputable def ouBoundedToLp : (ℝ →ᵇ ℝ) →L[ℝ] GaussianL2 :=
  BoundedContinuousFunction.toLp 2 pointSourceStandardGaussian ℝ

noncomputable def ouAffineAverage (f : ℝ →ᵇ ℝ) (t x : ℝ) : ℝ :=
  ∫ z, f (Real.sqrt (ouVariance t) * z + ouMean t * x) ∂pointSourceStandardGaussian

theorem ouFreeL2_affineAverage_ae (t : ℝ≥0) (f : ℝ →ᵇ ℝ) :
    ⇑(ouFreeL2Semigroup t (ouBoundedToLp f)) =ᵐ[pointSourceStandardGaussian]
      ouAffineAverage f t := by
  have hf := BoundedContinuousFunction.coeFn_toLp 2 pointSourceStandardGaussian ℝ f
  rcases eq_or_lt_of_le t.2 with h | ht
  · rw [show t = 0 from Subtype.ext h.symm]
    have hAvg : ouAffineAverage f 0 = f := by
      funext x
      simp [ouAffineAverage, ouVariance, ouMean, integral_const, measureReal_univ_eq_one]
    simpa [ouFreeL2Semigroup, ouBoundedToLp, hAvg] using hf
  apply (ouFreeL2Semigroup_apply_ae ht (ouBoundedToLp f)).mono
  intro x hx
  change ouFreeL2Semigroup t (ouBoundedToLp f) x = _
  rw [hx]
  calc
    _ = ∫ y, freeOUReferenceKernel t x y * f y ∂pointSourceStandardGaussian :=
      integral_congr_ae (hf.mono fun y hy => by
        rw [show ouBoundedToLp f y = f y from hy])
    _ = ∫ y, f y ∂ouTransitionMeasure t x := (integral_ouTransitionMeasure ht x f).symm
    _ = _ := by
      unfold ouAffineAverage
      rw [ouTransitionMeasure_eq_map (t := (t : ℝ)) ht x, integral_map (by fun_prop : Measurable
        (fun z : ℝ => Real.sqrt (ouVariance t) * z + ouMean t * x)).aemeasurable
        f.continuous.measurable.aestronglyMeasurable]

private theorem norm_ouAffineAverage_le (f : ℝ →ᵇ ℝ) (t x : ℝ) : |ouAffineAverage f t x| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  unfold ouAffineAverage
  simpa only [measureReal_univ_eq_one, mul_one] using norm_integral_le_of_norm_le_const
    (μ := pointSourceStandardGaussian) (ae_of_all _ fun z =>
      f.norm_coe_le_norm (Real.sqrt (ouVariance t) * z + ouMean t * x))

private theorem tendsto_ouFreeL2Semigroup_zero_bounded (f : ℝ →ᵇ ℝ) :
    Tendsto (fun t : ℝ≥0 => ouFreeL2Semigroup t (ouBoundedToLp f)) (𝓝 0)
      (𝓝 (ouBoundedToLp f)) := by
  have hf := BoundedContinuousFunction.coeFn_toLp 2 pointSourceStandardGaussian ℝ f
  have he (t : ℝ≥0) : ‖ouFreeL2Semigroup t (ouBoundedToLp f) - ouBoundedToLp f‖ ^ 2 =
      ∫ x, (ouAffineAverage f t x - f x) ^ 2 ∂pointSourceStandardGaussian := by
    rw [gaussianL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (ouFreeL2Semigroup t (ouBoundedToLp f)) (ouBoundedToLp f),
      ouFreeL2_affineAverage_ae t f, hf] with x hx h₁ h₂
    rw [hx, Pi.sub_apply, h₁, show ouBoundedToLp f x = f x from h₂]
  have hD := tendsto_integral_filter_of_norm_le_const (μ := pointSourceStandardGaussian)
    (l := 𝓝 (0 : ℝ≥0)) (F := fun t x => (ouAffineAverage f t x - f x) ^ 2)
    (f := fun _ => (0 : ℝ))
  rw [integral_zero] at hD
  have h := hD (Eventually.of_forall fun t => ?_) ⟨(2 * ‖f‖) ^ 2, ?_⟩ ?_
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh := (Real.continuous_sqrt.tendsto 0).comp h
    simpa only [Real.sqrt_zero, Function.comp_def, ← he, Real.sqrt_sq (norm_nonneg _)] using hh
  · have hm : Measurable (fun p : ℝ × ℝ => f
        (Real.sqrt (ouVariance t) * p.2 + ouMean t * p.1)) := f.continuous.measurable.comp (by fun_prop)
    exact ((hm.stronglyMeasurable.integral_prod_right'.measurable.sub
      f.continuous.measurable).pow_const 2).aestronglyMeasurable
  · exact Eventually.of_forall fun t => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      have h₁ := norm_ouAffineAverage_le f t x
      have h₂ : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
      exact (abs_sub _ _).trans (by linarith)
  · exact ae_of_all _ fun x => by
      have hm : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝 0) (𝓝 0) :=
        NNReal.continuous_coe.continuousAt
      simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (((tendsto_ouAffineAverage_zero f x).comp hm).sub (tendsto_const_nhds (x := f x))).pow 2

/-- The free OU operators converge strongly to the identity at zero. -/
theorem tendsto_ouFreeL2Semigroup_zero (f : GaussianL2) :
    Tendsto (fun t : ℝ≥0 => ouFreeL2Semigroup t f) (𝓝 0) (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hDense : DenseRange ouBoundedToLp :=
    BoundedContinuousFunction.toLp_denseRange (p := 2) ℝ pointSourceStandardGaussian ℝ (by norm_num)
  obtain ⟨g, hg⟩ := hDense.exists_dist_lt f (show 0 < e / 3 by positivity)
  have h := Metric.tendsto_nhds.mp (tendsto_ouFreeL2Semigroup_zero_bounded g) (e / 3) (by positivity)
  filter_upwards [h] with t ht
  have hCon : dist (ouFreeL2Semigroup t f) (ouFreeL2Semigroup t (ouBoundedToLp g)) ≤
      dist f (ouBoundedToLp g) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_ouKilledL2Semigroup_apply_le measurable_const (fun _ => ⟨le_rfl, le_rfl⟩) t _
  have htri := dist_triangle4 (ouFreeL2Semigroup t f)
    (ouFreeL2Semigroup t (ouBoundedToLp g)) (ouBoundedToLp g) f
  rw [dist_comm (ouBoundedToLp g) f] at htri
  linarith

/-- For every bounded nonnegative measurable stationary potential the
killed Gaussian Hilbert semigroup is strongly continuous at zero. -/
theorem tendsto_ouKilledL2Semigroup_zero {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) (f : GaussianL2) :
    Tendsto (fun t : ℝ≥0 => ouKilledL2Semigroup hF hFB t f) (𝓝 0) (𝓝 f) := by
  have hc : Tendsto (fun t : ℝ≥0 => (1 - Real.exp (-(B * t))) * ‖f‖) (𝓝 0) (𝓝 0) := by
    suffices Continuous (fun t : ℝ≥0 => (1 - Real.exp (-(B * t))) * ‖f‖) by
      simpa using this.tendsto 0
    fun_prop
  have hdiff : Tendsto (fun t : ℝ≥0 =>
      ouKilledL2Semigroup hF hFB t f - ouFreeL2Semigroup t f) (𝓝 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_ouKilledL2Semigroup_sub_free_apply_le hF hFB t f) hc
  simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_ouFreeL2Semigroup_zero f)

end SBM
