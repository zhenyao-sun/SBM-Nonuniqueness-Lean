import SBM.FreeHeatTestIntegral

open Filter MeasureTheory Set
open scoped Topology

namespace SBM

open private heatFlow_test_hasRightDeriv from SBM.FreeHeatTestIntegral

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private theorem heatFlow_eq_gaussian_all (f : ℝ → ℝ) (t x : ℝ) :
    heatFlow f t x = ∫ z, f (Real.sqrt t * z + x) ∂pointSourceStandardGaussian := by
  by_cases ht : 0 < t
  · exact heatFlow_eq_standardGaussian f ht x
  · simp [heatFlow, ht, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht)]

/-- Continuity of free heat applied to a bounded continuous time-dependent
family, including at zero lag. -/
theorem continuous_moving_heatFlow {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) {B : ℝ}
    (hB : ∀ r x, |f r x| ≤ B) (a x : ℝ) :
    Continuous (fun r => heatFlow (f r) (r - a) x) := by
  rw [continuous_iff_continuousAt]
  intro r
  unfold ContinuousAt
  simp_rw [heatFlow_eq_gaussian_all]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Eventually.of_forall fun s =>
      (hf.comp (show Continuous (fun z : ℝ => (s, Real.sqrt (s - a) * z + x)) by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact hB _ _
  · exact integrable_const _
  · exact ae_of_all _ fun z =>
      (hf.comp (show Continuous (fun s : ℝ => (s, Real.sqrt (s - a) * z + x)) by fun_prop)).tendsto r

private theorem moving_timeSlope_property {f d : ℝ → ℝ → ℝ}
    (hd : ∀ r x, HasDerivAt (fun s => f s x) (d r x) r)
    {r s : ℝ} (hrs : r < s) (x : ℝ) :
    ∃ v ∈ Ioo r s, (f s x - f r x) / (s - r) = d v x := by
  have hc : Continuous (fun u => f u x) :=
    continuous_iff_continuousAt.mpr fun u => (hd u x).continuousAt
  obtain ⟨v, hv, he⟩ := exists_deriv_eq_slope (f := fun u => f u x) hrs hc.continuousOn
    (fun u _ => (hd u x).differentiableAt.differentiableWithinAt)
  exact ⟨v, hv, he.symm.trans (hd v x).deriv⟩

private theorem tendsto_moving_timeSlope {f d : ℝ → ℝ → ℝ}
    (hdc : Continuous (fun p : ℝ × ℝ => d p.1 p.2))
    (hd : ∀ r x, HasDerivAt (fun s => f s x) (d r x) r)
    (r : ℝ) {v : ℝ → ℝ} (hv : ContinuousAt v r) :
    Tendsto (fun s => (f s (v s) - f r (v s)) / (s - r))
      (𝓝[>] r) (𝓝 (d r (v r))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hT := hdc.continuousAt (x := (r, v r))
  rw [Metric.continuousAt_iff] at hT
  obtain ⟨δ, hδ, hδc⟩ := hT ε hε
  have hNear : ∀ᶠ s in 𝓝[>] r, dist s r < δ :=
    (Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ, fun _ h => h⟩).filter_mono nhdsWithin_le_nhds
  have hvNear : ∀ᶠ s in 𝓝[>] r, dist (v s) (v r) < δ :=
    hv.tendsto.mono_left nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ)
  filter_upwards [hNear, hvNear, self_mem_nhdsWithin] with s hs hvs hsr
  obtain ⟨w, hw, he⟩ := moving_timeSlope_property hd hsr (v s)
  have hw' : dist w r < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw.1)]
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsr)] at hs
    linarith [hw.2]
  rw [he]
  exact hδc (x := (w, v s)) (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hw', hvs⟩)

private theorem moving_timeSlope_heat_tendsto {f d : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hdc : Continuous (fun p : ℝ × ℝ => d p.1 p.2))
    (hd : ∀ r x, HasDerivAt (fun s => f s x) (d r x) r)
    {B D : ℝ} (hB : ∀ r x, |f r x| ≤ B) (hD : ∀ r x, |d r x| ≤ D) (a r x : ℝ) :
    Tendsto (fun s => (heatFlow (f s) (s - a) x - heatFlow (f r) (s - a) x) / (s - r))
      (𝓝[>] r) (𝓝 (heatFlow (d r) (r - a) x)) := by
  let v (s z : ℝ) := Real.sqrt (s - a) * z + x
  have hv (s : ℝ) : Continuous (v s) := by unfold v; fun_prop
  have hslope : Tendsto (fun s => ∫ z, (f s (v s z) - f r (v s z)) / (s - r)
      ∂pointSourceStandardGaussian) (𝓝[>] r)
      (𝓝 (∫ z, d r (v r z) ∂pointSourceStandardGaussian)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => D)
    · exact Eventually.of_forall fun s =>
        (((hf.comp (continuous_const.prodMk (hv s))).sub
          (hf.comp (continuous_const.prodMk (hv s)))).div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ae_of_all _ fun z => by
        obtain ⟨w, _, he⟩ := moving_timeSlope_property hd hs (v s z)
        rw [Real.norm_eq_abs, he]
        exact hD _ _
    · exact integrable_const _
    · exact ae_of_all _ fun z => tendsto_moving_timeSlope hdc hd r
        (show ContinuousAt (fun s => v s z) r by unfold v; fun_prop)
  rw [heatFlow_eq_gaussian_all]
  refine hslope.congr' ?_
  exact Eventually.of_forall fun s => by
    change (∫ z, (f s (v s z) - f r (v s z)) / (s - r) ∂pointSourceStandardGaussian) =
      (heatFlow (f s) (s - a) x - heatFlow (f r) (s - a) x) / (s - r)
    rw [heatFlow_eq_gaussian_all (f s), heatFlow_eq_gaussian_all (f r)]
    have hi (w : ℝ) : Integrable (fun z => f w (v s z)) pointSourceStandardGaussian := by
      refine (integrable_const B).mono' ((hf.comp (continuous_const.prodMk (hv s))).aestronglyMeasurable) ?_
      exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hB w (v s z)
    rw [integral_div, integral_sub (hi s) (hi r)]

/-- For a smooth moving test, free heat differentiates in both the
heat lag and the time argument of the test. -/
theorem heatFlow_moving_eq_add_integral_generator
    {f d : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hdc : Continuous (fun p : ℝ × ℝ => d p.1 p.2))
    (hLap : Continuous (fun p : ℝ × ℝ => deriv (deriv (f p.1)) p.2))
    (hDiff : ∀ r, ContDiff ℝ 2 (f r))
    (hd : ∀ r x, HasDerivAt (fun s => f s x) (d r x) r)
    {B D L K : ℝ} (hB : ∀ r x, |f r x| ≤ B) (hD : ∀ r x, |d r x| ≤ D)
    (hL : ∀ r x, |deriv (f r) x| ≤ L)
    (hK : ∀ r x, |deriv (deriv (f r)) x| ≤ K)
    {a t : ℝ} (hat : a ≤ t) (x : ℝ) :
    heatFlow (f t) (t - a) x = f a x +
      ∫ r in a..t, heatFlow (fun y => d r y + deriv (deriv (f r)) y / 2) (r - a) x := by
  let G (r y : ℝ) := d r y + deriv (deriv (f r)) y / 2
  have hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := hdc.add (hLap.div_const _)
  have hGB (r y : ℝ) : |G r y| ≤ D + K / 2 := by
    refine (abs_add_le _ _).trans (add_le_add (hD r y) ?_)
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact div_le_div_of_nonneg_right (hK r y) (by norm_num)
  have hSmooth := continuous_moving_heatFlow hG hGB a x
  have hRight (r : ℝ) (hr : a ≤ r) :
      HasDerivWithinAt (fun s => heatFlow (f s) (s - a) x)
        (heatFlow (G r) (r - a) x) (Ici r) r := by
    have hStatic := heatFlow_test_hasRightDeriv (hDiff r) (hB r) (hL r) (hK r)
      (sub_nonneg.mpr hr) x
    have hLag : HasDerivWithinAt (fun s => heatFlow (f r) (s - a) x)
        (heatFlow (deriv (deriv (f r))) (r - a) x / 2) (Ici r) r := by
      simpa only [Function.comp_apply, mul_one] using hStatic.comp r
        ((hasDerivAt_id r).sub_const a).hasDerivWithinAt (fun s hs => sub_le_sub_right hs a)
    have hTime := moving_timeSlope_heat_tendsto hf hdc hd hB hD a r x
    have hLagSlope := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi_self : r ∉ Ioi r)).1
      (hLag.mono Ioi_subset_Ici_self)
    have he : heatFlow (G r) (r - a) x = heatFlow (d r) (r - a) x +
        heatFlow (deriv (deriv (f r))) (r - a) x / 2 := by
      have hlap : Measurable (deriv (deriv (f r))) :=
        hLap.measurable.comp (measurable_const.prodMk measurable_id)
      have hd' : Measurable (d r) := hdc.measurable.comp (measurable_const.prodMk measurable_id)
      have hb (y : ℝ) : |(1 / 2 : ℝ) * deriv (deriv (f r)) y| ≤ K / 2 := by
        refine (abs_mul _ _).trans_le ?_
        rw [abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        linarith [hK r y]
      have h := heatFlow_add_bounded hd' (hlap.const_mul (1 / 2 : ℝ)) (hD r) hb (r - a) x
      rw [heatFlow_const_mul] at h
      convert h using 2 <;> simp only [G, div_eq_mul_inv, one_mul, mul_comm]
    rw [he]
    apply HasDerivWithinAt.Ici_of_Ioi
    apply (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi_self : r ∉ Ioi r)).2
    refine (hTime.add hLagSlope).congr' ?_
    exact Eventually.of_forall fun s => by simp only [slope_def_field]; ring
  have hFTC (r : ℝ) :
      HasDerivAt (fun s => f a x + ∫ v in a..s, heatFlow (G v) (v - a) x)
        (heatFlow (G r) (r - a) x) r :=
    (intervalIntegral.integral_hasDerivAt_right (hSmooth.intervalIntegrable _ _)
      hSmooth.aestronglyMeasurable.stronglyMeasurableAtFilter hSmooth.continuousAt).const_add _
  have he : EqOn (fun r => heatFlow (f r) (r - a) x)
      (fun r => f a x + ∫ v in a..r, heatFlow (G v) (v - a) x) (Icc a t) := by
    apply eq_of_has_deriv_right_eq (f' := fun r => heatFlow (G r) (r - a) x)
    · exact fun r hr => hRight r hr.1
    · exact fun r _ => (hFTC r).hasDerivWithinAt
    · exact (continuous_moving_heatFlow hf hB a x).continuousOn
    · exact (continuous_iff_continuousAt.mpr fun r => (hFTC r).continuousAt).continuousOn
    · simp [heatFlow]
  exact he (right_mem_Icc.mpr hat)

end SBM
