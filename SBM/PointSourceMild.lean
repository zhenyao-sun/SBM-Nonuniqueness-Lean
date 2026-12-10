import SBM.PointSourceLimit

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

/-- Squaring a positive Gaussian kernel halves its variance, with the
normalizing factor given by its squared mass integral. -/
theorem heatKernel_sq_eq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    heatKernel r x ^ 2 = heatKernel (2 * r) 0 * heatKernel (r / 2) x := by
  have h₂ : 0 < 2 * r := by positivity
  have hh : 0 < r / 2 := by positivity
  have hA : 0 < Real.sqrt (2 * Real.pi * r) := by positivity
  have hB : 0 < Real.sqrt (2 * Real.pi * (2 * r)) := by positivity
  have hC : 0 < Real.sqrt (2 * Real.pi * (r / 2)) := by positivity
  have hnorm : Real.sqrt (2 * Real.pi * (2 * r)) * Real.sqrt (2 * Real.pi * (r / 2)) =
      Real.sqrt (2 * Real.pi * r) ^ 2 := by
    rw [← Real.sqrt_mul (by positivity), Real.sq_sqrt (by positivity),
      show 2 * Real.pi * (2 * r) * (2 * Real.pi * (r / 2)) = (2 * Real.pi * r) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hexp : -(x ^ 2) / (2 * r) + -(x ^ 2) / (2 * r) = -(x ^ 2) / (2 * (r / 2)) := by
    ring
  simp only [heatKernel, if_pos hr, if_pos h₂, if_pos hh,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one, mul_pow]
  rw [pow_two (Real.exp _), ← Real.exp_add, hexp, ← mul_assoc,
    ← mul_inv_rev, mul_comm (Real.sqrt (2 * Real.pi * (r / 2))), hnorm, inv_pow]

private theorem heatFlow_sq_le_pointSource_majorant {f : ℝ → ℝ} (hf : Measurable f)
    {q v r s : ℝ} (hq : 0 ≤ q) (hv : 0 < v) (hvs : v < s) (hvr : v ≤ r)
    (y x : ℝ) (hbound : ∀ z, 0 ≤ f z ∧ f z ≤ q * heatKernel r (z - y)) :
    heatFlow (fun z => f z ^ 2) (s - v) x ≤
      (q ^ 2 * pointSourceL1Constant * heatKernel (s / 2) 0) * (Real.sqrt v)⁻¹ := by
  have hr := hv.trans_le hvr
  let M := q * heatKernel r 0
  have hQ (z : ℝ) : q * heatKernel r (z - y) ≤ M :=
    mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr _) hq
  have hQB (z : ℝ) : |(q * heatKernel r (z - y)) ^ 2| ≤ M ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (mul_nonneg hq (heatKernel_nonneg _ _)) (hQ z) _
  have hFB (z : ℝ) : |f z ^ 2| ≤ M ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hbound z).1 ((hbound z).2.trans (hQ z)) _
  have hmeas : Measurable (fun z : ℝ => (q * heatKernel r (z - y)) ^ 2) :=
    (((continuous_heatKernel hr).comp
      (show Continuous (fun z : ℝ => z - y) by fun_prop)).measurable.const_mul q).pow_const _
  have hfun : (fun z => (q * heatKernel r (z - y)) ^ 2) =
      (fun z : ℝ => (q ^ 2 * heatKernel (2 * r) 0) * heatKernel (r / 2) (z - y)) := by
    funext z
    rw [mul_pow, heatKernel_sq_eq hr, mul_assoc]
  have hT : 0 < s / 2 := by linarith
  have hlag : s / 2 ≤ s - v + r / 2 := by linarith
  have hLag := heatKernel_zero_antitone hT hlag
  have hMass := heatKernel_zero_antitone (show 0 < 2 * v from mul_pos (by norm_num) hv)
    (show 2 * v ≤ 2 * r by linarith)
  calc
    _ ≤ heatFlow (fun z => (q * heatKernel r (z - y)) ^ 2) (s - v) x :=
      heatFlow_mono_bounded (hf.pow_const _) hmeas hFB hQB
        (fun z => pow_le_pow_left₀ (hbound z).1 (hbound z).2 _) _ _
    _ = q ^ 2 * heatKernel (2 * r) 0 * heatKernel (s - v + r / 2) (x - y) := by
      rw [hfun, heatFlow_const_mul,
        heatFlow_heatKernel_translate (by positivity : 0 < r / 2) (sub_nonneg.mpr hvs.le)]
    _ ≤ q ^ 2 * heatKernel (2 * v) 0 * heatKernel (s / 2) 0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hMass (sq_nonneg q))
        ((heatKernel_le_at_zero (hT.trans_le hlag) _).trans hLag)
        (heatKernel_nonneg _ _) (mul_nonneg (sq_nonneg q) (heatKernel_nonneg _ _))
    _ = _ := by rw [heatKernel_two_zero_eq_invSqrt hv]; ring

private theorem pointSource_heatFlow_squares_tendsto {q y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q y u) (hq : 0 ≤ q) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0)) {V : ℕ → ℝ × ℝ → ℝ}
    (hV : ∀ n, IsRegularizedPointSource q (r n) y (V n))
    {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x : ℝ) :
    Tendsto (fun n => heatFlow (fun z => V n (v, z) ^ 2) t x) atTop
      (𝓝 (heatFlow (fun z => u (v, z) ^ 2) t x)) := by
  let M := q * heatKernel v 0
  have hM (n : ℕ) (z : ℝ) : V n (v, z) ∈ Icc 0 M := by
    obtain ⟨h₁, h₂, _⟩ := (hV n).2 v hv.le z
    refine ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_left ?_ hq)⟩
    exact (heatKernel_le_at_zero (by linarith [hr n] : 0 < v + r n) _).trans
      (heatKernel_zero_antitone hv (by linarith [hr n]))
  simp only [heatFlow, if_pos ht]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => heatKernel t (x - z) * M ^ 2)
  · have hk : Continuous (fun z : ℝ => heatKernel t (x - z)) :=
      (continuous_heatKernel ht).comp (by fun_prop)
    have hm : Measurable (fun z : ℝ => (v, z)) := measurable_const.prodMk measurable_id
    exact Eventually.of_forall fun n =>
      (hk.measurable.mul (((hV n).1.comp hm).pow_const _)).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hM n z).1 (hM n z).2 2)
        (heatKernel_nonneg _ _)
  · exact (integrable_heatKernel_sub ht x).mul_const (M ^ 2)
  · exact ae_of_all _ fun z => (hu.tendsto_of_sequence hr hr₀ hV hv z).pow 2 |>.const_mul _

/-- The Gaussian-regularized limit satisfies the mild absorption equation
with the free evolution of a point mass as its initial term. -/
theorem IsPointSourceLimit.mild {q y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q y u) (hq : 0 ≤ q) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    u (s, x) = q * heatKernel s (x - y) -
      (1 / 2 : ℝ) * heatDuhamel (fun p => u p ^ 2) 0 s x := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose V hV using fun n : ℕ => exists_isRegularizedPointSource hq (hr n) y
  have hd : Tendsto (fun n => heatDuhamel (fun p => V n p ^ 2) 0 s x) atTop
      (𝓝 (heatDuhamel (fun p => u p ^ 2) 0 s x)) := by
    unfold heatDuhamel
    let K := q ^ 2 * pointSourceL1Constant * heatKernel (s / 2) 0
    apply tendsto_integral_filter_of_dominated_convergence (fun v => K * (Real.sqrt v)⁻¹)
    · have harg : Measurable (fun v : ℝ => (x, v)) := measurable_const.prodMk measurable_id
      exact Eventually.of_forall fun n =>
        ((measurable_heatFlow_source_varying ((hV n).1.pow_const 2) s).comp harg).aestronglyMeasurable
    · exact Eventually.of_forall fun n => (ae_restrict_mem measurableSet_Ioo).mono fun v hv => by
        rw [Real.norm_of_nonneg (heatFlow_nonneg_of_nonneg (fun z => sq_nonneg _) _ _)]
        exact heatFlow_sq_le_pointSource_majorant
          ((hV n).1.comp (measurable_const.prodMk measurable_id)) hq hv.1 hv.2
          (le_add_of_nonneg_right (hr n).le) y x
          (fun z => ⟨((hV n).2 v hv.1.le z).1, ((hV n).2 v hv.1.le z).2.1⟩)
    · exact (integrableOn_invSqrt_pos hs.le).const_mul K
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun v hv =>
        pointSource_heatFlow_squares_tendsto hu hq hr hr₀ hV hv.1 (sub_pos.mpr hv.2) x
  have harg : Tendsto (fun n => s + r n) atTop (𝓝 s) := by
    simpa only [add_zero] using tendsto_const_nhds.add hr₀ (a := s)
  have hk := ((continuousAt_heatKernel_variance hs (x - y)).tendsto.comp harg).const_mul q
  have he : (fun n => V n (s, x)) = fun n => q * heatKernel (s + r n) (x - y) -
      (1 / 2 : ℝ) * heatDuhamel (fun p => V n p ^ 2) 0 s x := by
    funext n
    rw [((hV n).2 s hs.le x).2.2, quadraticAbsorptionMap, sub_zero, heatFlow_const_mul,
      heatFlow_heatKernel_translate (hr n) hs.le]
  have h := hu.tendsto_of_sequence hr hr₀ hV hs x
  rw [he] at h
  exact tendsto_nhds_unique h (hk.sub (hd.const_mul _))

end SBM
