import SBM.Duhamel

open MeasureTheory Set

namespace SBM

private theorem integrable_heatProduct {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => heatKernel t (x - y) * f y) := by
  have hk : Continuous (fun y : ℝ => heatKernel t (x - y)) :=
    (continuous_heatKernel ht).comp (continuous_const.sub continuous_id)
  refine ((integrable_heatKernel_sub ht x).mul_const M).mono'
    (hk.measurable.mul hf).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hM y) (heatKernel_nonneg _ _)

theorem heatFlow_add_bounded {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ} (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |g y| ≤ N) (t x : ℝ) :
    heatFlow (fun y => f y + g y) t x = heatFlow f t x + heatFlow g t x := by
  by_cases ht : 0 < t
  · simp only [heatFlow, if_pos ht, mul_add]
    exact integral_add (integrable_heatProduct hf hM ht x) (integrable_heatProduct hg hN ht x)
  · simp [heatFlow, ht]

theorem heatFlow_const_mul (f : ℝ → ℝ) (C t x : ℝ) :
    heatFlow (fun y => C * f y) t x = C * heatFlow f t x := by
  by_cases ht : 0 < t
  · simp only [heatFlow, if_pos ht, mul_left_comm (heatKernel t _), integral_const_mul]
  · simp [heatFlow, ht]

theorem heatFlow_mono_bounded {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M N : ℝ} (hM : ∀ y, |f y| ≤ M) (hN : ∀ y, |g y| ≤ N)
    (hle : ∀ y, f y ≤ g y) (t x : ℝ) : heatFlow f t x ≤ heatFlow g t x := by
  by_cases ht : 0 < t
  · rw [heatFlow, if_pos ht, heatFlow, if_pos ht]
    exact integral_mono (integrable_heatProduct hf hM ht x) (integrable_heatProduct hg hN ht x)
      (fun y => mul_le_mul_of_nonneg_left (hle y) (heatKernel_nonneg _ _))
  · simpa [heatFlow, ht] using hle x

theorem heatFlow_nonneg_of_nonneg {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (t x : ℝ) :
    0 ≤ heatFlow f t x := by
  by_cases ht : 0 < t
  · rw [heatFlow, if_pos ht]
    exact integral_nonneg (fun y => mul_nonneg (heatKernel_nonneg _ _) (hf y))
  · simpa [heatFlow, ht] using hf x

@[simp] theorem heatFlow_const (C t x : ℝ) :
    heatFlow (fun _ => C) t x = C := by
  by_cases ht : 0 < t
  · rw [heatFlow, if_pos ht, integral_mul_const, integral_heatKernel_sub ht x, one_mul]
  · simp [heatFlow, ht]

private theorem measurable_heatKernel_uncurry :
    Measurable (fun p : ℝ × ℝ => heatKernel p.1 p.2) := by
  unfold heatKernel
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  fun_prop

/-- Measurability in the source time and convolution location. -/
theorem measurable_heatFlow_source_varying {g : ℝ × ℝ → ℝ} (hg : Measurable g) (c : ℝ) :
    Measurable (fun p : ℝ × ℝ => heatFlow (fun y => g (p.2, y)) (c - p.2) p.1) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      heatKernel (c - p.1.2) (p.1.1 - p.2) * g (p.1.2, p.2)) :=
    (measurable_heatKernel_uncurry.comp
      ((measurable_const.sub measurable_fst.snd).prodMk (measurable_fst.fst.sub measurable_snd))).mul
      (hg.comp (measurable_fst.snd.prodMk measurable_snd))
  unfold heatFlow
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_snd))
    hm.stronglyMeasurable.integral_prod_right'.measurable (hg.comp (measurable_snd.prodMk measurable_fst))

private theorem integrable_heatKernel_mul_timed {G : ℝ × ℝ → ℝ} (hG : Measurable G)
    {a c τ M : ℝ} (hτ : 0 < τ) (hM : ∀ v ∈ Ioo a c, ∀ y, |G (y, v)| ≤ M) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => heatKernel τ (x - p.1) * G p)
      ((volume : Measure ℝ).prod (volume.restrict (Ioo a c))) := by
  let ν : Measure ℝ := volume.restrict (Ioo a c)
  have hK : Measurable (fun y => heatKernel τ (x - y)) :=
    ((continuous_heatKernel hτ).comp
      (show Continuous (fun y : ℝ => x - y) by fun_prop)).measurable
  have hdom : Integrable (fun p : ℝ × ℝ => heatKernel τ (x - p.1) * M)
      ((volume : Measure ℝ).prod ν) := by
    have hconst : Integrable (fun _ : ℝ => M) ν :=
      integrableOn_const (by simp [Real.volume_Ioo])
    exact (integrable_heatKernel_sub hτ x).mul_prod hconst
  refine hdom.mono' ((hK.comp measurable_fst).mul hG).aestronglyMeasurable ?_
  have hv : ∀ᵐ p ∂((volume : Measure ℝ).prod ν), p.2 ∈ Ioo a c :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Ioo)
  exact hv.mono fun p hp => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hM p.2 hp p.1) (heatKernel_nonneg _ _)

/-- Applying a heat step after a time integral is equivalent to increasing
the lag of each source slice by that step. -/
theorem heatFlow_heatDuhamel {g : ℝ × ℝ → ℝ} (hg : Measurable g) {a c s M : ℝ}
    (hcs : c ≤ s) (hM : ∀ v ∈ Ioo a c, ∀ y, |g (v, y)| ≤ M) (x : ℝ) :
    heatFlow (heatDuhamel g a c) (s - c) x =
      ∫ v in Ioo a c, heatFlow (fun y => g (v, y)) (s - v) x := by
  rcases hcs.eq_or_lt with rfl | hcs
  · simp [heatFlow, heatDuhamel]
  have hτ := sub_pos.mpr hcs
  let G : ℝ × ℝ → ℝ := fun p => heatFlow (fun y => g (p.2, y)) (c - p.2) p.1
  have hG : Measurable G := measurable_heatFlow_source_varying hg c
  have hb (v : ℝ) (hv : v ∈ Ioo a c) (y : ℝ) : |G (y, v)| ≤ M :=
    abs_heatFlow_le (hg.comp (measurable_const.prodMk measurable_id)) (hM v hv) _ _
  rw [heatFlow, if_pos hτ]
  calc
    _ = ∫ y, ∫ v in Ioo a c, heatKernel (s - c) (x - y) * G (y, v) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun y => (integral_const_mul _ _).symm)
    _ = ∫ v in Ioo a c, ∫ y, heatKernel (s - c) (x - y) * G (y, v) :=
      integral_integral_swap (integrable_heatKernel_mul_timed hG hτ hb x)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      dsimp only [G]
      have hvM : Measurable (fun y : ℝ => g (v, y)) :=
        hg.comp (measurable_const.prodMk measurable_id)
      have h := heatFlow_semigroup hvM (hM v hv) hτ.le (sub_nonneg.mpr hv.2.le) x
      rw [heatFlow, if_pos hτ, show s - c + (c - v) = s - v by ring] at h
      exact h

/-- Propagating an intermediate mild state by the free heat semigroup moves
all source lags to the terminal time. -/
theorem heatFlow_mildHeat {f : ℝ → ℝ} (hf : Measurable f) {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {u : ℝ → ℝ} {a c s M N : ℝ} (hac : a ≤ c) (hcs : c ≤ s)
    (hM : ∀ x, |f x| ≤ M) (hN : ∀ v ∈ Ioo a c, ∀ x, |g (v, x)| ≤ N)
    (hc : ∀ y, u y = heatFlow f (c - a) y + heatDuhamel g a c y) (x : ℝ) :
    heatFlow u (s - c) x =
      heatFlow f (s - a) x + ∫ v in Ioo a c, heatFlow (fun y => g (v, y)) (s - v) x := by
  have harg : Measurable (fun y : ℝ => (c - a, y)) := measurable_const.prodMk measurable_id
  have harg' : Measurable (fun y : ℝ => (c, y)) := measurable_const.prodMk measurable_id
  have hf' : Measurable (heatFlow f (c - a)) := by
    change Measurable ((fun p : ℝ × ℝ => heatFlow f p.1 p.2) ∘ (fun y : ℝ => (c - a, y)))
    exact (measurable_heatFlow_pair hf).comp harg
  have hg' : Measurable (heatDuhamel g a c) := by
    change Measurable ((fun p : ℝ × ℝ => heatDuhamel g a p.1 p.2) ∘ (fun y : ℝ => (c, y)))
    exact (measurable_heatDuhamel hg a).comp harg'
  have hb₁ : ∀ y, |heatFlow f (c - a) y| ≤ M := abs_heatFlow_le hf hM (c - a)
  have hb₂ : ∀ y, |heatDuhamel g a c y| ≤ N * (c - a) := abs_heatDuhamel_le hg hac hN
  have hsum := heatFlow_add_bounded hf' hg' hb₁ hb₂ (s - c) x
  have hflow := heatFlow_semigroup hf hM (sub_nonneg.mpr hcs) (sub_nonneg.mpr hac) x
  have hsource := heatFlow_heatDuhamel hg hcs hN x
  calc
    _ = heatFlow (fun y => heatFlow f (c - a) y + heatDuhamel g a c y) (s - c) x :=
      congrArg (fun z : ℝ → ℝ => heatFlow z (s - c) x) (funext hc)
    _ = heatFlow (heatFlow f (c - a)) (s - c) x + heatFlow (heatDuhamel g a c) (s - c) x := hsum
    _ = heatFlow f ((s - c) + (c - a)) x +
        (∫ v in Ioo a c, heatFlow (fun y => g (v, y)) (s - v) x) :=
      congrArg₂ (· + ·) hflow hsource
    _ = _ := congrArg (fun t => heatFlow f t x + _) (by ring)

/-- Mild heat evolution with a bounded source restarts at any intermediate
time in the slab. -/
theorem mildHeat_restart {f : ℝ → ℝ} (hf : Measurable f) {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {u : ℝ × ℝ → ℝ} {a c s M N : ℝ} (hac : a ≤ c) (hcs : c ≤ s)
    (hM : ∀ x, |f x| ≤ M) (hN : ∀ v ∈ Ioo a s, ∀ x, |g (v, x)| ≤ N)
    (hc : ∀ y, u (c, y) = heatFlow f (c - a) y + heatDuhamel g a c y)
    (hs : ∀ y, u (s, y) = heatFlow f (s - a) y + heatDuhamel g a s y) (x : ℝ) :
    u (s, x) = heatFlow (fun y => u (c, y)) (s - c) x + heatDuhamel g c s x := by
  have hNc : ∀ v ∈ Ioo a c, ∀ x, |g (v, x)| ≤ N := fun v hv =>
    hN v ⟨hv.1, hv.2.trans_le hcs⟩
  rw [hs, heatFlow_mildHeat hf hg hac hcs hM hNc hc, add_assoc]
  congr 1
  let F : ℝ → ℝ := fun v => heatFlow (fun y => g (v, y)) (s - v) x
  have hInt : IntegrableOn F (Ioo a s) := integrableOn_heatFlow_source hg hN x
  have hLeft : IntervalIntegrable F volume a c := (intervalIntegrable_iff_integrableOn_Ioo_of_le hac).mpr
    (hInt.mono_set (Ioo_subset_Ioo_right hcs))
  have hRight : IntervalIntegrable F volume c s := (intervalIntegrable_iff_integrableOn_Ioo_of_le hcs).mpr
    (hInt.mono_set (Ioo_subset_Ioo_left hac))
  change (∫ v in Ioo a s, F v) = (∫ v in Ioo a c, F v) + ∫ v in Ioo c s, F v
  simpa only [intervalIntegral.integral_of_le hac, intervalIntegral.integral_of_le hcs,
    intervalIntegral.integral_of_le (hac.trans hcs), integral_Ioc_eq_integral_Ioo] using
    (intervalIntegral.integral_add_adjacent_intervals hLeft hRight).symm

end SBM
