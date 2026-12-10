import SBM.HeatFlowInitialDerivative

open MeasureTheory Filter Set
open scoped Topology

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private theorem heatFlow_eq_gaussian_nonneg (f : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatFlow f t x = ∫ z, f (Real.sqrt t * z + x) ∂pointSourceStandardGaussian := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [heatFlow]
  · exact heatFlow_eq_standardGaussian f h x

/-- Bounded continuous data give joint heat-flow continuity including
time zero, with the original data on the initial slice. -/
theorem continuousOn_heatFlow_closed {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ => heatFlow f p.1 p.2)
      (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  let F (p : ℝ × ℝ) (z : ℝ) := f (Real.sqrt p.1 * z + p.2)
  have hmeas (p : ℝ × ℝ) : AEStronglyMeasurable (F p) pointSourceStandardGaussian :=
    (hf.comp (show Continuous (fun z : ℝ => Real.sqrt p.1 * z + p.2) by fun_prop)).aestronglyMeasurable
  have hc : Continuous (fun p => ∫ z, F p z ∂pointSourceStandardGaussian) := by
    rw [continuous_iff_continuousAt]
    intro p
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · exact Eventually.of_forall hmeas
    · exact Eventually.of_forall fun q => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact hM _
    · exact integrable_const M
    · exact ae_of_all _ fun z =>
        (hf.comp (show Continuous (fun q : ℝ × ℝ => Real.sqrt q.1 * z + q.2) by fun_prop)).tendsto p
  exact hc.continuousOn.congr fun p hp => heatFlow_eq_gaussian_nonneg f hp.1 p.2

/-- A bounded classical derivative can be moved from the heat kernel
onto its data. The formula also holds at the initial slice. -/
theorem hasDerivAt_heatFlow_move_to_data {f f' : ℝ → ℝ}
    (hf : Continuous f) (hf' : Measurable f') (hd : ∀ y, HasDerivAt f (f' y) y)
    {M N : ℝ} (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |f' y| ≤ N) (t x : ℝ) :
    HasDerivAt (heatFlow f t) (heatFlow f' t x) x := by
  by_cases ht : 0 < t
  · rw [show heatFlow f t = (fun y => ∫ z, f (Real.sqrt t * z + y) ∂pointSourceStandardGaussian) from
      funext (heatFlow_eq_standardGaussian f ht), heatFlow_eq_standardGaussian f' ht]
    have hmeas (y : ℝ) :
        AEStronglyMeasurable (fun z => f (Real.sqrt t * z + y)) pointSourceStandardGaussian :=
      (hf.comp (show Continuous (fun z : ℝ => Real.sqrt t * z + y) by fun_prop)).aestronglyMeasurable
    have hi : Integrable (fun z => f (Real.sqrt t * z + x)) pointSourceStandardGaussian :=
      (integrable_const M).mono' (hmeas x) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact hM _)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y z => f (Real.sqrt t * z + y)) (F' := fun y z => f' (Real.sqrt t * z + y))
      (bound := fun _ => N) (show (0 : ℝ) < 1 by norm_num) (Eventually.of_forall hmeas) hi
      (hf'.comp (by fun_prop : Measurable (fun z : ℝ => Real.sqrt t * z + x))).aestronglyMeasurable
      (ae_of_all _ fun z y _ => by rw [Real.norm_eq_abs]; exact hN _)
      (integrable_const N)
      (ae_of_all _ fun z y _ => by
        simpa only [Function.comp_apply, mul_one] using (hd (Real.sqrt t * z + y)).comp y
          ((hasDerivAt_id y).const_add (Real.sqrt t * z)))).2
  · rw [show heatFlow f t = f from funext (fun y => if_neg ht), show heatFlow f' t x = f' x from if_neg ht]
    exact hd x

/-- When the source has a bounded spatial derivative, one Duhamel
derivative may be moved onto the source without a singular time factor. -/
theorem heatDuhamelSpatialDerivative_eq_of_data
    {g g' : ℝ × ℝ → ℝ} {a s M N : ℝ} {x : ℝ}
    (hg : Measurable g) (hg' : Measurable g')
    (hM : ∀ r ∈ Ioo a s, ∀ y, |g (r, y)| ≤ M)
    (hN : ∀ r ∈ Ioo a s, ∀ y, |g' (r, y)| ≤ N)
    (hd : ∀ r ∈ Ioo a s, ∀ y, HasDerivAt (fun z => g (r, z)) (g' (r, y)) y) :
    heatDuhamelSpatialDerivative g a s x = heatDuhamel g' a s x := by
  unfold heatDuhamelSpatialDerivative heatDuhamel
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  have he := hasDerivAt_heatFlow (hg.comp (measurable_const.prodMk measurable_id))
    (hM r hr) (sub_pos.mpr hr.2) x
  have he' := hasDerivAt_heatFlow_move_to_data
    (continuous_iff_continuousAt.mpr fun y => (hd r hr y).continuousAt)
    (hg'.comp (measurable_const.prodMk measurable_id)) (hd r hr)
    (hM r hr) (hN r hr) (s - r) x
  exact he.unique he'

private theorem continuousOn_slab_of_boundary_bound
    {F : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {a T : ℝ}
    (hF : ContinuousOn F (Ioc a T ×ˢ (univ : Set ℝ))) (hb : ContinuousAt b a) (hba : b a = 0)
    (hbound : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), |F p| ≤ b p.1) :
    ContinuousOn F (Icc a T ×ˢ (univ : Set ℝ)) := by
  intro p hp
  rcases hp.1.1.eq_or_lt with h | h
  · have hzero : F p = 0 := by
      have hh := hbound p hp
      rw [← h, hba] at hh
      exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    rw [ContinuousWithinAt, hzero]
    have hb' : Tendsto (fun q : ℝ × ℝ => b q.1)
        (𝓝[Icc a T ×ˢ (univ : Set ℝ)] p) (𝓝 0) := by
      have hc : ContinuousAt (fun q : ℝ × ℝ => b q.1) p :=
        (h ▸ hb).comp continuousAt_fst
      have he : b p.1 = 0 := h.symm ▸ hba
      rw [← he]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    apply squeeze_zero_norm' ?_ hb'
    filter_upwards [self_mem_nhdsWithin] with q hq
    simpa only [Real.norm_eq_abs] using hbound q hq
  · have hsets : Icc a T ×ˢ (univ : Set ℝ) ∩ {q : ℝ × ℝ | a < q.1} =
        Ioc a T ×ˢ (univ : Set ℝ) := by
      ext q
      simp only [mem_inter_iff, mem_prod, mem_Icc, mem_Ioc, mem_univ, and_true, mem_setOf_eq]
      exact ⟨fun hh => ⟨hh.2, hh.1.2⟩, fun hh => ⟨⟨hh.1.le, hh.2⟩, hh.1⟩⟩
    rw [← continuousWithinAt_inter ((isOpen_lt continuous_const continuous_fst).mem_nhds h),
      hsets]
    exact hF p ⟨⟨h, hp.1.2⟩, hp.2⟩

/-- The undifferentiated Duhamel term extends continuously to its zero
initial slice, even for merely measurable bounded sources. -/
theorem continuousOn_heatDuhamel_closed {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {a T M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ v ∈ Icc a T, ∀ y, |g (v, y)| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ => heatDuhamel g a p.1 p.2)
      (Icc a T ×ˢ (univ : Set ℝ)) := by
  refine continuousOn_slab_of_boundary_bound (continuousOn_heatDuhamel hg hM₀ hM)
    (b := fun s => M * (s - a)) (by fun_prop) (by simp) ?_
  intro p hp
  exact abs_heatDuhamel_le hg hp.1.1 (fun r hr => hM r ⟨hr.1.le, hr.2.le.trans hp.1.2⟩) p.2

/-- The first spatial derivative of the Duhamel term also extends
continuously to zero on the initial slice. -/
theorem continuousOn_heatDuhamelSpatialDerivative_closed {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {a T M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ v ∈ Icc a T, ∀ y, |g (v, y)| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ => heatDuhamelSpatialDerivative g a p.1 p.2)
      (Icc a T ×ˢ (univ : Set ℝ)) := by
  refine continuousOn_slab_of_boundary_bound (continuousOn_heatDuhamelSpatialDerivative hg hM₀ hM)
    (b := fun s => 2 * M * Real.sqrt 2 * Real.sqrt (s - a)) (by fun_prop) (by simp) ?_
  intro p hp
  exact abs_heatDuhamelSpatialDerivative_le hg hp.1.1
    (fun r hr => hM r ⟨hr.1.le, hr.2.le.trans hp.1.2⟩) p.2

end SBM
