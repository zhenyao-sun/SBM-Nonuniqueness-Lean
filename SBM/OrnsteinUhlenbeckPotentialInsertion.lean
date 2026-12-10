import SBM.OrnsteinUhlenbeckStrongContinuity

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction Nat

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- The spatial action of one insertion, with the time integral outside
both Gaussian transitions. -/
theorem integral_ouKernelTerm_one_mul {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (f : ℝ →ᵇ ℝ) :
    (∫ y, ouKernelTerm A 1 t x y * f y ∂pointSourceStandardGaussian) =
      ∫ r in Ioo 0 t, ∫ z, freeOUReferenceKernel (t - r) x z * A z *
        (∫ y, freeOUReferenceKernel r z y * f y ∂pointSourceStandardGaussian)
        ∂pointSourceStandardGaussian := by
  let k := freeOUReferenceKernel
  let m := pointSourceStandardGaussian
  let g : ℝ → ℝ → ℝ → ℝ := fun r z y => k (t - r) x z * A z * k r z y
  let G : ℝ → ℝ → ℝ := fun y r => (∫ z, g r z y ∂m) * f y
  have hGm : Measurable (fun p : ℝ × ℝ => G p.1 p.2) := by
    have h₁ : Measurable (fun p : (ℝ × ℝ) × ℝ => (t - p.1.2, x, p.2)) := by fun_prop
    have h₂ : Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2, p.1.1)) := by fun_prop
    have hg : Measurable (fun p : (ℝ × ℝ) × ℝ => g p.1.2 p.2 p.1.1) := by
      change Measurable (fun p : (ℝ × ℝ) × ℝ =>
        freeOUReferenceKernel (t - p.1.2) x p.2 * A p.2 * freeOUReferenceKernel p.1.2 p.2 p.1.1)
      have ha : Measurable (fun p : (ℝ × ℝ) × ℝ => freeOUReferenceKernel (t - p.1.2) x p.2) :=
        Measurable.comp
          (g := fun p : ℝ × ℝ × ℝ => freeOUReferenceKernel p.1 p.2.1 p.2.2)
          (f := fun p : (ℝ × ℝ) × ℝ => (t - p.1.2, x, p.2)) measurable_freeOUReferenceKernel h₁
      have hb : Measurable (fun p : (ℝ × ℝ) × ℝ => freeOUReferenceKernel p.1.2 p.2 p.1.1) :=
        Measurable.comp
          (g := fun p : ℝ × ℝ × ℝ => freeOUReferenceKernel p.1 p.2.1 p.2.2)
          (f := fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2, p.1.1)) measurable_freeOUReferenceKernel h₂
      exact (ha.mul (hA.comp measurable_snd)).mul hb
    have htime : Measurable (fun p : ℝ × ℝ => ∫ z, g p.2 z p.1 ∂m) :=
      (hg.stronglyMeasurable.integral_prod_right' (ν := m)).measurable
    change Measurable (fun p : ℝ × ℝ => (∫ z, g p.2 z p.1 ∂m) * f p.1)
    exact htime.mul (f.continuous.measurable.comp measurable_fst)
  have hnorm (r y : ℝ) (hr : r ∈ Ioo 0 t) :
      ‖G y r‖ ≤ (B * ‖f‖) * k t x y := by
    have hp := ouKernelTerm_integrand_bound hA hB hAB 0 hr x y
    have h₀ : 0 ≤ ∫ z, g r z y ∂m := integral_nonneg hp.2.1
    have h₁ : (∫ z, g r z y ∂m) ≤ B * k t x y := by
      simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using hp.2.2
    change ‖(∫ z, g r z y ∂m) * f y‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg h₀]
    exact (mul_le_mul h₁ (f.norm_coe_le_norm y) (norm_nonneg _)
      (mul_nonneg hB (freeOUReferenceKernel_pos ht x y).le)).trans_eq (by ring)
  have hK : Integrable (fun y => k t x y) m := by
    simpa only [mul_one] using
      integrable_freeOUReferenceKernel_mul_right ht x (integrable_const (1 : ℝ))
  have hh : Integrable (fun p : ℝ × ℝ => G p.1 p.2)
      (m.prod (volume.restrict (Ioo 0 t))) := by
    have hMaj : Integrable (fun p : ℝ × ℝ => ((B * ‖f‖) * k t x p.1) * (1 : ℝ))
        (m.prod (volume.restrict (Ioo 0 t))) :=
      (hK.const_mul _).mul_prod (integrableOn_const (by simp [Real.volume_Ioo]))
    refine hMaj.mono' hGm.aestronglyMeasurable ?_
    apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet
      {p : ℝ × ℝ | ‖G p.1 p.2‖ ≤ ((B * ‖f‖) * k t x p.1) * 1} from ?_)).mpr
    · refine ae_of_all _ fun y => (ae_restrict_iff' measurableSet_Ioo).mpr
          (ae_of_all _ fun r hr => ?_)
      exact (hnorm r y hr).trans_eq (by simp)
    · have hm : Measurable (fun p : ℝ × ℝ => k t x p.1) := by
        have harg : Continuous (fun p : ℝ × ℝ => (x, p.1)) :=
          continuous_const.prodMk continuous_fst
        exact ((continuous_freeOUReferenceKernel ht).comp harg).measurable
      exact measurableSet_le hGm.norm ((hm.const_mul _).mul_const _)
  have hAt (r : ℝ) (hr : r ∈ Ioo 0 t) :
      (∫ y, G y r ∂m) =
        ∫ z, k (t - r) x z * A z * (∫ y, k r z y * f y ∂m) ∂m := by
    have htr : 0 < t - r := sub_pos.mpr hr.2
    let H : ℝ × ℝ → ℝ := fun p => g r p.2 p.1 * f p.1
    have hHm : Measurable H := by
      have h₁ : Measurable (fun p : ℝ × ℝ => (t - r, x, p.2)) := by fun_prop
      have h₂ : Measurable (fun p : ℝ × ℝ => (r, p.2, p.1)) := by fun_prop
      change Measurable (fun p : ℝ × ℝ =>
        freeOUReferenceKernel (t - r) x p.2 * A p.2 * freeOUReferenceKernel r p.2 p.1 * f p.1)
      exact (((measurable_freeOUReferenceKernel.comp h₁).mul (hA.comp measurable_snd)).mul
        (measurable_freeOUReferenceKernel.comp h₂)).mul (f.continuous.measurable.comp measurable_fst)
    have hI : Integrable H (m.prod m) := by
      refine (integrable_prod_iff hHm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y => ?_, ?_⟩
      · exact ((ouKernelTerm_integrand_bound hA hB hAB 0 hr x y).1).mul_const (f y)
      · have he (y : ℝ) : (∫ z, ‖H (y, z)‖ ∂m) = ‖G y r‖ := by
          have hp (z : ℝ) : 0 ≤ g r z y :=
            (ouKernelTerm_integrand_bound hA hB hAB 0 hr x y).2.1 z
          change (∫ z, ‖g r z y * f y‖ ∂m) = ‖(∫ z, g r z y ∂m) * f y‖
          simp_rw [norm_mul, Real.norm_of_nonneg (integral_nonneg hp),
            Real.norm_of_nonneg (hp _), integral_mul_const]
        simp_rw [he]
        have hmap : Measurable (fun y : ℝ => (y, r)) := by fun_prop
        exact (hK.const_mul (B * ‖f‖)).mono' (hGm.comp hmap).norm.aestronglyMeasurable
          (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hnorm r y hr)
    calc
      _ = ∫ y, ∫ z, H (y, z) ∂m ∂m := by
        simp only [H, G, integral_mul_const]
      _ = ∫ z, ∫ y, H (y, z) ∂m ∂m := integral_integral_swap hI
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          dsimp only
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun _ => by dsimp [H, g]; ring)
  calc
    _ = ∫ y, (∫ r in Ioo 0 t, G y r) ∂m := by
      simp only [ouKernelTerm, ouKernelInsertion, G, integral_mul_const, g, m, k]
    _ = ∫ r in Ioo 0 t, ∫ y, G y r ∂m := integral_integral_swap (f := G) hh
    _ = _ := setIntegral_congr_fun measurableSet_Ioo hAt

private theorem continuous_ouAffineAverage (f : ℝ →ᵇ ℝ) :
    Continuous (fun p : ℝ × ℝ => ouAffineAverage f p.1 p.2) := by
  have hMean : Continuous ouMean := by unfold ouMean; fun_prop
  have hVar : Continuous ouVariance := by unfold ouVariance; fun_prop
  have hAt (p : ℝ × ℝ) : Continuous (fun z : ℝ => f
      (Real.sqrt (ouVariance p.1) * z + ouMean p.1 * p.2)) :=
    f.continuous.comp ((continuous_const.mul continuous_id).add continuous_const)
  exact continuous_of_dominated (fun p => (hAt p).aestronglyMeasurable)
    (fun p => ae_of_all _ fun z => f.norm_coe_le_norm _) (integrable_const ‖f‖)
    (ae_of_all _ fun z => f.continuous.comp (by fun_prop))

private theorem ouAffineAverage_bound (f : ℝ →ᵇ ℝ) (t x : ℝ) :
    |ouAffineAverage f t x| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  unfold ouAffineAverage
  simpa only [measureReal_univ_eq_one, mul_one] using norm_integral_le_of_norm_le_const
    (μ := pointSourceStandardGaussian) (ae_of_all _ fun z =>
      f.norm_coe_le_norm (Real.sqrt (ouVariance t) * z + ouMean t * x))

private theorem ouAffineAverage_eq_transition (f : ℝ →ᵇ ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ouAffineAverage f t x =
      ∫ y, freeOUReferenceKernel t x y * f y ∂pointSourceStandardGaussian := by
  rw [← integral_ouTransitionMeasure ht x f, ouTransitionMeasure_eq_map ht x]
  exact (integral_map (by fun_prop : Measurable (fun z : ℝ =>
    Real.sqrt (ouVariance t) * z + ouMean t * x)).aemeasurable
    f.continuous.measurable.aestronglyMeasurable).symm

private noncomputable def ouInsertionAffine (A : ℝ → ℝ) (f : ℝ →ᵇ ℝ) (t r x : ℝ) : ℝ :=
  ∫ z, A (Real.sqrt (ouVariance (t - r)) * z + ouMean (t - r) * x) *
    ouAffineAverage f r (Real.sqrt (ouVariance (t - r)) * z + ouMean (t - r) * x)
      ∂pointSourceStandardGaussian

private theorem continuous_ouInsertionAffine {A : ℝ → ℝ} (hA : Continuous A)
    {B : ℝ} (hAB : ∀ z, A z ∈ Icc 0 B) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    Continuous (fun p : ℝ × ℝ => ouInsertionAffine A f p.1 p.2 x) := by
  have hMean : Continuous ouMean := by unfold ouMean; fun_prop
  have hVar : Continuous ouVariance := by unfold ouVariance; fun_prop
  let Y : (ℝ × ℝ) → ℝ → ℝ := fun p z =>
    Real.sqrt (ouVariance (p.1 - p.2)) * z + ouMean (p.1 - p.2) * x
  have hY₁ (p : ℝ × ℝ) : Continuous (Y p) := by dsimp [Y]; fun_prop
  have hY₂ (z : ℝ) : Continuous (fun p => Y p z) := by dsimp [Y]; fun_prop
  change Continuous (fun p : ℝ × ℝ =>
    ∫ z, A (Y p z) * ouAffineAverage f p.2 (Y p z) ∂pointSourceStandardGaussian)
  refine continuous_of_dominated (bound := fun _ => B * ‖f‖)
    (fun p => ?_) (fun p => ?_) (integrable_const _) ?_
  · have hArg : Continuous (fun z => (p.2, Y p z)) := continuous_const.prodMk (hY₁ p)
    exact (((hA.comp (hY₁ p)).mul ((continuous_ouAffineAverage f).comp hArg))).aestronglyMeasurable
  · exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hAB (Y p z)).1]
      exact mul_le_mul (hAB (Y p z)).2 (ouAffineAverage_bound f _ _) (abs_nonneg _)
        ((hAB 0).1.trans (hAB 0).2)
  · exact ae_of_all _ fun z => by
      have hArg : Continuous (fun p : ℝ × ℝ => (p.2, Y p z)) := continuous_snd.prodMk (hY₂ z)
      have havg : Continuous (fun p : ℝ × ℝ => ouAffineAverage f p.2 (Y p z)) :=
        Continuous.comp (g := fun p : ℝ × ℝ => ouAffineAverage f p.1 p.2)
          (f := fun p : ℝ × ℝ => (p.2, Y p z)) (continuous_ouAffineAverage f) hArg
      exact (hA.comp (hY₂ z)).mul havg

private theorem ouInsertionAffine_bound {A : ℝ → ℝ} {B : ℝ}
    (hAB : ∀ z, A z ∈ Icc 0 B) (f : ℝ →ᵇ ℝ) (t r x : ℝ) :
    |ouInsertionAffine A f t r x| ≤ B * ‖f‖ := by
  unfold ouInsertionAffine
  rw [← Real.norm_eq_abs]
  have hb := (hAB 0).1.trans (hAB 0).2
  let Y : ℝ → ℝ := fun z => Real.sqrt (ouVariance (t - r)) * z + ouMean (t - r) * x
  have hb' (z : ℝ) : ‖A (Y z) * ouAffineAverage f r (Y z)‖ ≤ B * ‖f‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hAB (Y z)).1]
    exact mul_le_mul (hAB (Y z)).2 (ouAffineAverage_bound f r (Y z)) (abs_nonneg _) hb
  simpa only [measureReal_univ_eq_one, mul_one] using
    norm_integral_le_of_norm_le_const (μ := pointSourceStandardGaussian) (ae_of_all _ hb')

private theorem integral_ouKernelTerm_one_mul_div_eq_affine {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t)
    (x : ℝ) (f : ℝ →ᵇ ℝ) :
    (∫ y, ouKernelTerm A 1 t x y * f y ∂pointSourceStandardGaussian) / t =
      ∫ r in Ioo 0 1, ouInsertionAffine A f t (t * r) x := by
  rw [integral_ouKernelTerm_one_mul hA hB hAB ht x f]
  have he :
      (∫ r in Ioo 0 t, ∫ z, freeOUReferenceKernel (t - r) x z * A z *
        (∫ y, freeOUReferenceKernel r z y * f y ∂pointSourceStandardGaussian)
        ∂pointSourceStandardGaussian) = ∫ r in Ioo 0 t, ouInsertionAffine A f t r x := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    simp only [← ouAffineAverage_eq_transition f hr.1, mul_assoc]
    rw [← integral_ouTransitionMeasure (sub_pos.mpr hr.2) x]
    have ha : Measurable (fun z => A z * ouAffineAverage f r z) := by
      have hArg : Continuous (fun z : ℝ => (r, z)) := continuous_const.prodMk continuous_id
      exact hA.mul (((continuous_ouAffineAverage f).comp hArg).measurable)
    rw [ouTransitionMeasure_eq_map (sub_pos.mpr hr.2) x, integral_map (by fun_prop : Measurable
      (fun z : ℝ => Real.sqrt (ouVariance (t - r)) * z + ouMean (t - r) * x)).aemeasurable
      ha.aestronglyMeasurable]
    rfl
  rw [he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (fun r => ouInsertionAffine A f t r x) ht.ne',
    mul_zero, mul_one, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The first insertion divided by time tends to multiplication by the
bonus potential on bounded continuous tests. -/
theorem tendsto_ouKernelTerm_one_mul_div {A : ℝ → ℝ} (hA : Continuous A)
    {B : ℝ} (hAB : ∀ z, A z ∈ Icc 0 B) (x : ℝ) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun t : ℝ => (∫ y, ouKernelTerm A 1 t x y * f y ∂pointSourceStandardGaussian) / t)
      (𝓝[>] 0) (𝓝 (A x * f x)) := by
  let g := fun t r => ouInsertionAffine A f t (t * r) x
  have hC (r : ℝ) : Continuous (fun t : ℝ => g t r) := by
    have hp : Continuous (fun t : ℝ => (t, t * r)) := continuous_id.prodMk (continuous_id.mul continuous_const)
    exact Continuous.comp (g := fun p : ℝ × ℝ => ouInsertionAffine A f p.1 p.2 x)
      (f := fun t : ℝ => (t, t * r)) (continuous_ouInsertionAffine hA hAB f x) hp
  have hM (t : ℝ) : Measurable (g t) := by
    have hp : Continuous (fun r : ℝ => (t, t * r)) := continuous_const.prodMk (continuous_const.mul continuous_id)
    exact (Continuous.comp (g := fun p : ℝ × ℝ => ouInsertionAffine A f p.1 p.2 x)
      (f := fun r : ℝ => (t, t * r)) (continuous_ouInsertionAffine hA hAB f x) hp).measurable
  have hz (r : ℝ) : g 0 r = A x * f x := by
    dsimp only [g, ouInsertionAffine, ouAffineAverage]
    simp only [zero_mul, ouVariance, ouMean, neg_zero, Real.exp_zero,
      sub_self, Real.sqrt_zero, zero_add, zero_div, one_mul, integral_const,
      measureReal_univ_eq_one, one_smul]
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioo (0 : ℝ) 1)) (l := 𝓝[>] (0 : ℝ))
    (F := g) (f := fun _ => A x * f x) (fun _ => B * ‖f‖)
  have hI : Integrable (fun _ : ℝ => B * ‖f‖) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hb (t r : ℝ) : ‖g t r‖ ≤ B * ‖f‖ := by
    rw [Real.norm_eq_abs]
    exact ouInsertionAffine_bound hAB f t (t * r) x
  have hPoint (r : ℝ) : Tendsto (fun t => g t r) (𝓝[>] 0) (𝓝 (A x * f x)) := by
    rw [← hz r]
    exact ((hC r).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim := h (Eventually.of_forall fun t => (hM t).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ (hb t)) hI (ae_of_all _ hPoint)
  rw [integral_const] at hlim
  have hOne : (volume.restrict (Ioo (0 : ℝ) 1)).real univ = 1 := by
    simp [measureReal_def, Real.volume_Ioo]
  rw [hOne, one_smul] at hlim
  apply hlim.congr'
  exact (show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).mono fun t ht =>
    (integral_ouKernelTerm_one_mul_div_eq_affine hA.measurable ((hAB 0).1.trans (hAB 0).2)
      hAB ht x f).symm

end SBM
