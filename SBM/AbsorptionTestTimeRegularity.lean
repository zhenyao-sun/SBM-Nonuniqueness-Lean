import SBM.AbsorptionTestSpatialRegularity

open MeasureTheory Filter Set
open scoped Topology

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- The normalized Duhamel term of a bounded source converges to the
source value at the left endpoint when it is continuous from the slab. -/
theorem tendsto_heatDuhamel_average_at_restart {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {c T M : ℝ} (hcT : c < T) (x : ℝ)
    (hc : ContinuousWithinAt g (Icc c T ×ˢ (univ : Set ℝ)) (c, x))
    (hM : ∀ v ∈ Icc c T, ∀ y, |g (v, y)| ≤ M) :
    Tendsto (fun t : ℝ => heatDuhamel g c (c + t) x / t) (𝓝[>] 0)
      (𝓝 (g (c, x))) := by
  let A (t r : ℝ) := heatFlow (fun y => g (c + t * r, y)) (c + t - (c + t * r)) x
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < T - c :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ((eventually_lt_nhds (sub_pos.mpr hcT)).filter_mono nhdsWithin_le_nhds)
  have htime (t r : ℝ) (ht : 0 < t ∧ t < T - c) (hr : r ∈ Ioo (0 : ℝ) 1) :
      c + t * r ∈ Icc c T := by
    have h := mul_lt_mul_of_pos_left hr.2 ht.1
    exact ⟨by linarith [mul_pos ht.1 hr.1], by linarith⟩
  have hAlim (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun t => A t r) (𝓝[>] 0) (𝓝 (g (c, x))) := by
    let p (t z : ℝ) := (c + t * r, Real.sqrt (c + t - (c + t * r)) * z + x)
    have he : (∫ _ : ℝ, g (c, x) ∂pointSourceStandardGaussian) = g (c, x) := by simp
    rw [← he]
    refine (tendsto_integral_filter_of_dominated_convergence
      (μ := pointSourceStandardGaussian) (F := fun t z => g (p t z)) (f := fun _ => g (c, x))
      (fun _ => M) ?_ ?_ (integrable_const _) ?_).congr' ?_
    · exact Eventually.of_forall fun _ => (hg.comp (by fun_prop)).aestronglyMeasurable
    · exact hsmall.mono fun t ht => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact hM _ (htime t r ht hr) _
    · refine ae_of_all _ fun z => hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hp : Continuous (fun t => p t z) := by unfold p; fun_prop
        simpa [p] using (hp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · exact hsmall.mono fun t ht => ⟨htime t r ht hr, mem_univ _⟩
    · exact hsmall.mono fun t ht => by
        have hl : 0 < c + t - (c + t * r) := by
          have h := mul_lt_mul_of_pos_left hr.2 ht.1
          linarith
        exact (heatFlow_eq_standardGaussian (fun y => g (c + t * r, y)) hl x).symm
  have hA : Tendsto (fun t => ∫ r in Ioo (0 : ℝ) 1, A t r) (𝓝[>] 0) (𝓝 (g (c, x))) := by
    have he : (∫ _r in Ioo (0 : ℝ) 1, g (c, x)) = g (c, x) := by simp
    rw [← he]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · exact Eventually.of_forall fun t =>
        ((measurable_heatFlow_source_varying hg (c + t)).comp
          (measurable_const.prodMk (show Measurable (fun r : ℝ => c + t * r) by fun_prop))).aestronglyMeasurable
    · exact hsmall.mono fun t ht => (ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
        rw [Real.norm_eq_abs]
        exact abs_heatFlow_le (hg.comp (measurable_const.prodMk measurable_id))
          (hM _ (htime t r ht hr)) _ _
    · exact integrableOn_const (by simp [Real.volume_Ioo])
    · exact (ae_restrict_mem measurableSet_Ioo).mono hAlim
  refine hA.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  let f (v : ℝ) := heatFlow (fun y => g (v, y)) (c + t - v) x
  calc
    (∫ r in Ioo (0 : ℝ) 1, A t r) = ∫ r in (0 : ℝ)..1, f (c + t * r) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ = t⁻¹ * (∫ v in c..(c + t), f v) := by
      rw [intervalIntegral.integral_comp_add_mul f ht₀.ne', mul_zero, mul_one, add_zero, smul_eq_mul]
    _ = heatDuhamel g c (c + t) x / t := by
      rw [heatDuhamel_eq_intervalIntegral g (by linarith), div_eq_inv_mul]

/-- The forward deterministic generator of a quadratic absorption test. -/
noncomputable def absorptionTestGenerator (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (absorptionSpaceDeriv (absorptionSpaceDeriv u) p - u p ^ 2) / 2

theorem AbsorptionTestSpatialC2.continuous_generator {u : ℝ × ℝ → ℝ} {a T : ℝ}
    (h : AbsorptionTestSpatialC2 u a T) :
    ContinuousOn (absorptionTestGenerator u) (Icc a T ×ˢ (univ : Set ℝ)) :=
  (h.second_continuous.sub (h.value_continuous.pow 2)).div_const 2

private theorem absorptionTest_hasRightDeriv {f : ℝ → ℝ} (hf : Continuous f)
    {a T M R : ℝ} (hM : ∀ x, |f x| ≤ M)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u)
    (hR : ∀ s ∈ Icc a T, ∀ x, |u (s, x)| ≤ R)
    (hmild : ∀ s ∈ Icc a T, ∀ x, u (s, x) = quadraticAbsorptionMap f u a s x)
    (hC : AbsorptionTestSpatialC2 u a T) {c : ℝ} (hc : c ∈ Ico a T) (x : ℝ) :
    HasDerivWithinAt (fun s => u (s, x)) (absorptionTestGenerator u (c, x)) (Ici c) c := by
  have hc' : c ∈ Icc a T := ⟨hc.1, hc.2.le⟩
  obtain ⟨D, _, hD⟩ := hC.first_bound
  obtain ⟨E, _, hE⟩ := hC.second_bound
  have hheat := tendsto_heatFlow_initialDerivative (hC.slices c hc') (hR c hc')
    (fun y => hD (c, y) ⟨hc', mem_univ _⟩) (fun y => hE (c, y) ⟨hc', mem_univ _⟩) x
  let g (p : ℝ × ℝ) := u p ^ 2
  have hg : Measurable g := hu.pow_const 2
  have habs := tendsto_heatDuhamel_average_at_restart hg hc.2 x
    ((hC.value_continuous.pow 2) (c, x) ⟨hc', mem_univ _⟩ |>.mono fun p hp =>
      ⟨⟨hc.1.trans hp.1.1, hp.1.2⟩, hp.2⟩)
    (M := R ^ 2) (fun r hr y => by
      change |u (r, y) ^ 2| ≤ R ^ 2
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hR r ⟨hc.1.trans hr.1, hr.2⟩ y) 2)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < T - c :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (sub_pos.mpr hc.2)).filter_mono nhdsWithin_le_nhds)
  have hdiff : Tendsto (fun t : ℝ => (u (c + t, x) - u (c, x)) / t) (𝓝[>] 0)
      (𝓝 (absorptionTestGenerator u (c, x))) := by
    have h := hheat.sub (habs.const_mul (1 / 2 : ℝ))
    rw [show deriv (deriv (fun y => u (c, y))) x / 2 - (1 / 2 : ℝ) * g (c, x) =
        absorptionTestGenerator u (c, x) by unfold absorptionTestGenerator absorptionSpaceDeriv g; ring] at h
    refine h.congr' (hsmall.mono fun t ht => ?_)
    have hct : c + t ∈ Icc a T := ⟨by linarith [hc.1, ht.1], by linarith [ht.2]⟩
    have hres := quadraticAbsorption_restart hf.measurable hu hc.1 (by linarith [ht.1] : c ≤ c + t)
      hM (fun r hr => hR r ⟨hr.1.le, hr.2.le.trans hct.2⟩) (hmild c hc') (hmild _ hct) x
    dsimp
    rw [hres, quadraticAbsorptionMap, add_sub_cancel_left]
    unfold g
    ring
  apply HasDerivWithinAt.Ici_of_Ioi
  apply (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi_self : c ∉ Ioi c)).mpr
  have hsub : Tendsto (fun s : ℝ => s - c) (𝓝[>] c) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun s : ℝ => s - c) := by fun_prop
      simpa only [sub_self] using (hcont.tendsto c).mono_left (nhdsWithin_le_nhds (s := Ioi c))
    · exact (show ∀ᶠ s : ℝ in 𝓝[>] c, c < s from self_mem_nhdsWithin).mono
        fun s hs => sub_pos.mpr hs
  refine (hdiff.comp hsub).congr' (Eventually.of_forall fun s => ?_)
  simp [slope_def_field]

/-- A bounded, spatially (C^2) mild solution satisfies the exact time
integral of its generator, with no endpoint correction. In particular
the closed-slab time derivative is continuous and has the generator value. -/
theorem quadraticAbsorption_classical_time_closed
    {f : ℝ → ℝ} (hf : Continuous f) {a T M R : ℝ} (haT : a ≤ T)
    (hM : ∀ x, |f x| ≤ M) {u : ℝ × ℝ → ℝ} (hu : Measurable u)
    (hR : ∀ s ∈ Icc a T, ∀ x, |u (s, x)| ≤ R)
    (hmild : ∀ s ∈ Icc a T, ∀ x, u (s, x) = quadraticAbsorptionMap f u a s x)
    (hC : AbsorptionTestSpatialC2 u a T) :
    (∀ s ∈ Icc a T, ∀ x, u (s, x) = u (a, x) + ∫ r in a..s, absorptionTestGenerator u (r, x)) ∧
    ∀ s ∈ Icc a T, ∀ x,
      HasDerivWithinAt (fun r => u (r, x)) (absorptionTestGenerator u (s, x)) (Icc a T) s := by
  have hcut (r : ℝ) : max a (min T r) ∈ Icc a T :=
    ⟨le_max_left _ _, max_le haT (min_le_left _ _)⟩
  have hclamp (r : ℝ) (hr : r ∈ Icc a T) : max a (min T r) = r := by
    rw [min_eq_right hr.2, max_eq_right hr.1]
  have hext (x : ℝ) : Continuous (fun r => absorptionTestGenerator u (max a (min T r), x)) :=
    hC.continuous_generator.comp_continuous
      (show Continuous (fun r : ℝ => (max a (min T r), x)) by fun_prop)
      (fun r => ⟨hcut r, mem_univ _⟩)
  have hFTC (x r : ℝ) :
      HasDerivAt (fun s => u (a, x) + ∫ v in a..s, absorptionTestGenerator u (max a (min T v), x))
        (absorptionTestGenerator u (max a (min T r), x)) r :=
    (intervalIntegral.integral_hasDerivAt_right ((hext x).intervalIntegrable _ _)
      (hext x).aestronglyMeasurable.stronglyMeasurableAtFilter (hext x).continuousAt).const_add _
  have heq (x : ℝ) : EqOn (fun s => u (s, x))
      (fun s => u (a, x) + ∫ v in a..s, absorptionTestGenerator u (max a (min T v), x)) (Icc a T) := by
    apply eq_of_has_deriv_right_eq (f' := fun s => absorptionTestGenerator u (s, x))
    · exact fun _ hs => absorptionTest_hasRightDeriv hf hM hu hR hmild hC hs x
    · intro s hs
      have hd := (hFTC x s).hasDerivWithinAt (s := Ici s)
      rw [hclamp s ⟨hs.1, hs.2.le⟩] at hd
      exact hd
    · exact hC.value_continuous.comp
        (show Continuous (fun s : ℝ => (s, x)) by fun_prop).continuousOn (fun _ hs => ⟨hs, mem_univ _⟩)
    · exact (continuous_iff_continuousAt.mpr fun s => (hFTC x s).continuousAt).continuousOn
    · simp
  refine ⟨?_, ?_⟩
  · intro s hs x
    rw [show u (s, x) = u (a, x) + ∫ v in a..s,
      absorptionTestGenerator u (max a (min T v), x) from heq x hs]
    congr 1
    exact intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le hs.1] at hr
      rw [hclamp r ⟨hr.1, hr.2.trans hs.2⟩]
  · intro s hs x
    have hd := (hFTC x s).hasDerivWithinAt (s := Icc a T)
    rw [hclamp s hs] at hd
    exact hd.congr (heq x) (heq x hs)

end SBM
