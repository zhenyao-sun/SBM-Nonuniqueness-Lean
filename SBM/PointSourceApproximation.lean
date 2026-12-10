import SBM.PointSourceHeatBounds

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

/-- Spatially integrating a nonnegative Duhamel source preserves its mass
after each heat step. A finite uniform bound on the source mass suffices. -/
theorem integral_heatDuhamel_nonneg_eq {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {a s B : ℝ} (hi : ∀ v ∈ Ioo a s, Integrable (fun x => g (v, x)))
    (hn : ∀ v ∈ Ioo a s, ∀ x, 0 ≤ g (v, x))
    (hb : ∀ v ∈ Ioo a s, (∫ x, g (v, x)) ≤ B) :
    Integrable (heatDuhamel g a s) ∧
      (∫ x, heatDuhamel g a s x) = ∫ v in Ioo a s, ∫ x, g (v, x) := by
  let ν : Measure ℝ := volume.restrict (Ioo a s)
  let F : ℝ × ℝ → ℝ := fun p => heatFlow (fun y => g (p.2, y)) (s - p.2) p.1
  have hF : Measurable F := measurable_heatFlow_source_varying hg s
  have hν : ∀ᵐ v ∂ν, v ∈ Ioo a s := ae_restrict_mem measurableSet_Ioo
  have hP : Integrable F ((volume : Measure ℝ).prod ν) := by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
    constructor
    · exact hν.mono fun v hv => integrable_heatFlow_L1 (hi v hv) (s - v)
    · have hmeas : AEStronglyMeasurable (fun v => ∫ x, ‖F (x, v)‖) ν := by
        have hm : Measurable (fun p : ℝ × ℝ => ‖F (p.2, p.1)‖) :=
          (hF.comp measurable_swap).norm
        exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      refine (integrableOn_const (C := B) (by simp [Real.volume_Ioo])).mono' hmeas ?_
      refine hν.mono (fun v hv => ?_)
      have hnonneg (x : ℝ) : 0 ≤ F (x, v) := heatFlow_nonneg_of_nonneg (hn v hv) _ _
      rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg (F (x, v))))]
      simp_rw [Real.norm_of_nonneg (hnonneg _)]
      exact (integral_heatFlow_eq (hi v hv) (s - v)).le.trans (hb v hv)
  refine ⟨hP.integral_prod_left, ?_⟩
  calc
    _ = ∫ v in Ioo a s, ∫ x, F (x, v) := integral_integral_swap hP
    _ = _ := setIntegral_congr_fun measurableSet_Ioo (fun v hv => integral_heatFlow_eq (hi v hv) (s - v))

/-- An (L^1) input gives the usual pointwise heat smoothing bound. -/
theorem abs_heatFlow_le_L1 {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (x : ℝ)
    (hf : Integrable f) :
    |heatFlow f t x| ≤ heatKernel t 0 * ∫ y, |f y| := by
  have hmeas : AEStronglyMeasurable (fun y => |heatKernel t (x - y) * f y|) volume := by
    have hc : Continuous (fun y : ℝ => heatKernel t (x - y)) :=
      (continuous_heatKernel ht).comp (continuous_const.sub continuous_id)
    simpa only [Real.norm_eq_abs] using (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable).norm
  have hbound (y : ℝ) : |heatKernel t (x - y) * f y| ≤ heatKernel t 0 * |f y| := by
    rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (heatKernel_le_at_zero ht _) (abs_nonneg _)
  have hdom := hf.abs.const_mul (heatKernel t 0)
  have hprod : Integrable (fun y => |heatKernel t (x - y) * f y|) :=
    hdom.mono' hmeas (ae_of_all _ fun y => (Real.norm_of_nonneg (abs_nonneg _)).symm ▸ hbound y)
  rw [heatFlow, if_pos ht]
  calc
    _ ≤ ∫ y, |heatKernel t (x - y) * f y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, heatKernel t 0 * |f y| := integral_mono hprod hdom hbound
    _ = _ := integral_const_mul _ _

theorem heatKernel_zero_antitone {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    heatKernel s 0 ≤ heatKernel r 0 := by
  have hs := hr.trans_le hrs
  simp only [heatKernel, if_pos hr, if_pos hs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hrs (by positivity)))

/-- The numerical constant in the integrated squared Gaussian estimate. -/
noncomputable def pointSourceL1Constant : ℝ := (Real.sqrt (4 * Real.pi))⁻¹

theorem pointSourceL1Constant_pos : 0 < pointSourceL1Constant := by
  unfold pointSourceL1Constant
  positivity

theorem heatKernel_two_zero_eq_invSqrt {r : ℝ} (hr : 0 < r) :
    heatKernel (2 * r) 0 = pointSourceL1Constant * (Real.sqrt r)⁻¹ := by
  have h := show 2 * Real.pi * (2 * r) = (4 * Real.pi) * r by ring
  simp only [heatKernel, if_pos (show 0 < 2 * r by positivity), ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [h, Real.sqrt_mul (by positivity), mul_inv_rev, pointSourceL1Constant, mul_comm]

theorem integrableOn_invSqrt_pos {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun v => (Real.sqrt v)⁻¹) (Ioo 0 s) := by
  have hi : IntegrableOn (fun v => v ^ (-(1 / 2) : ℝ)) (Ioo 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  refine hi.congr ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_)
  dsimp only
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hv.1.le]

theorem integral_invSqrt_pos {s : ℝ} (hs : 0 ≤ s) :
    (∫ v in Ioo 0 s, (Real.sqrt v)⁻¹) = 2 * Real.sqrt s := by
  calc
    _ = ∫ v in Ioo 0 s, v ^ (-(1 / 2) : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro v hv
      dsimp only
      rw [Real.rpow_neg hv.1.le, ← Real.sqrt_eq_rpow]
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs,
        integral_rpow (Or.inl (by norm_num : -1 < (-(1 / 2) : ℝ))),
        show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
        sub_zero, ← Real.sqrt_eq_rpow]
      ring

/-- The mild equation for Gaussian regularization of a point mass at (y),
with the established free Gaussian domination. -/
def IsRegularizedPointSource (q ε y : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  Measurable u ∧ ∀ s ≥ 0, ∀ x,
    0 ≤ u (s, x) ∧ u (s, x) ≤ q * heatKernel (s + ε) (x - y) ∧
      u (s, x) = quadraticAbsorptionMap (fun z => q * heatKernel ε (z - y)) u 0 s x

theorem exists_isRegularizedPointSource {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (y : ℝ) :
    ∃ u, IsRegularizedPointSource q ε y u := by
  simpa only [IsRegularizedPointSource, sub_zero] using exists_regularizedPointSource_absorption hq hε 0 y

private theorem integral_sq_heatKernel_translate {r : ℝ} (hr : 0 < r) (y : ℝ) :
    (∫ x, heatKernel r (x - y) ^ 2) = heatKernel (2 * r) 0 := by
  simpa only [show ∀ x : ℝ, x - y = -(y - x) by intro x; ring, heatKernel_neg] using
    integral_sq_heatKernel_sub hr y

private theorem integrable_sq_heatKernel_translate {r : ℝ} (hr : 0 < r) (y : ℝ) :
    Integrable (fun x => heatKernel r (x - y) ^ 2) := by
  have h := integrable_heatKernel_mul_heatKernel hr hr y y
  simpa only [show ∀ x : ℝ, y - x = -(x - y) by intro x; ring, heatKernel_neg, ← pow_two] using h

theorem IsRegularizedPointSource.integrable_slice {q ε y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsRegularizedPointSource q ε y u) (hε : 0 < ε) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x => u (s, x)) :=
  (integral_regularizedPointSource_le (hu.1.comp (measurable_const.prodMk measurable_id))
    (by positivity : 0 < s + ε) y (fun x => (hu.2 s hs x).1) (fun x => (hu.2 s hs x).2.1)).1

theorem IsRegularizedPointSource.integrable_sq_slice {q ε y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsRegularizedPointSource q ε y u) (hε : 0 < ε) {s : ℝ}
    (hs : 0 ≤ s) :
    Integrable (fun x => u (s, x) ^ 2) ∧
      (∫ x, u (s, x) ^ 2) ≤ q ^ 2 * heatKernel (2 * (s + ε)) 0 := by
  have hsε : 0 < s + ε := by positivity
  have hM (x : ℝ) : u (s, x) ^ 2 ≤ q ^ 2 * heatKernel (s + ε) (x - y) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hu.2 s hs x).1 (hu.2 s hs x).2.1 2
  have hdom := (integrable_sq_heatKernel_translate hsε y).const_mul (q ^ 2)
  have hmeas : Measurable (fun x => u (s, x) ^ 2) :=
    (hu.1.comp (measurable_const.prodMk measurable_id)).pow_const _
  have hi : Integrable (fun x => u (s, x) ^ 2) :=
    hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hM x)
  exact ⟨hi, (integral_mono hi hdom hM).trans_eq (by
    rw [integral_const_mul, integral_sq_heatKernel_translate hsε y])⟩

/-- The early-time loss of mass relative to free heat propagation is uniform
in the Gaussian regularization parameter. -/
theorem IsRegularizedPointSource.l1_free_error {q ε y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsRegularizedPointSource q ε y u) (hε : 0 < ε) {s : ℝ}
    (hs : 0 ≤ s) :
    (∫ x, |u (s, x) - q * heatKernel (s + ε) (x - y)|) ≤
      q ^ 2 * pointSourceL1Constant * Real.sqrt s := by
  let g : ℝ × ℝ → ℝ := fun p => u p ^ 2
  have hg : Measurable g := hu.1.pow_const _
  have hu₁ (v : ℝ) (hv : v ∈ Ioo 0 s) : Integrable (fun x => g (v, x)) :=
    (hu.integrable_sq_slice hε hv.1.le).1
  have hmass (v : ℝ) (hv : v ∈ Ioo 0 s) : (∫ x, g (v, x)) ≤ q ^ 2 * heatKernel (2 * ε) 0 :=
    (hu.integrable_sq_slice hε hv.1.le).2.trans
      (mul_le_mul_of_nonneg_left (heatKernel_zero_antitone (by positivity)
        (by linarith [hv.1])) (sq_nonneg q))
  have hD := integral_heatDuhamel_nonneg_eq hg hu₁ (fun v hv x => sq_nonneg _) hmass
  have hdom := (integrableOn_invSqrt_pos hs).const_mul (q ^ 2 * pointSourceL1Constant)
  have hB (v : ℝ) (hv : v ∈ Ioo 0 s) :
      (∫ x, g (v, x)) ≤ (q ^ 2 * pointSourceL1Constant) * (Real.sqrt v)⁻¹ := by
    rw [mul_assoc, ← heatKernel_two_zero_eq_invSqrt hv.1]
    exact (hu.integrable_sq_slice hε hv.1.le).2.trans
      (mul_le_mul_of_nonneg_left (heatKernel_zero_antitone (show 0 < 2 * v from mul_pos (by norm_num) hv.1) (by linarith))
        (sq_nonneg q))
  have hEq (x : ℝ) : |u (s, x) - q * heatKernel (s + ε) (x - y)| =
      (1 / 2 : ℝ) * heatDuhamel g 0 s x := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hu.2 s hs x).2.1)]
    rw [(hu.2 s hs x).2.2, quadraticAbsorptionMap, sub_zero, heatFlow_const_mul,
      heatFlow_heatKernel_translate hε hs]
    dsimp only [g]
    ring
  calc
    _ = (1 / 2 : ℝ) * ∫ x, heatDuhamel g 0 s x := by simp_rw [hEq, integral_const_mul]
    _ ≤ (1 / 2 : ℝ) * ∫ v in Ioo 0 s, (q ^ 2 * pointSourceL1Constant) * (Real.sqrt v)⁻¹ := by
      rw [hD.2]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply setIntegral_mono_on _ hdom measurableSet_Ioo hB
      exact hdom.mono' (hg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => by
          rw [Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg (u (v, x)))]
          exact hB v hv)
    _ = _ := by rw [integral_const_mul, integral_invSqrt_pos hs]; ring

/-- A Gaussian with variance in a positive compact interval is dominated by
the Gaussian at the upper endpoint times the ratio of prefactors. -/
theorem heatKernel_le_of_variance_mem {a t b : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b)
    (x : ℝ) : heatKernel t x ≤
      (Real.sqrt (2 * Real.pi * b) / Real.sqrt (2 * Real.pi * a)) * heatKernel b x := by
  have ht := ha.trans_le hat
  have hb := ht.trans_le htb
  have hnorm : (Real.sqrt (2 * Real.pi * t))⁻¹ ≤ (Real.sqrt (2 * Real.pi * a))⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hat (by positivity)))
  have hexp : Real.exp (-(x ^ 2) / (2 * t)) ≤ Real.exp (-(x ^ 2) / (2 * b)) := by
    apply Real.exp_le_exp.mpr
    simp only [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
      (mul_le_mul_of_nonneg_left htb (by norm_num)))
  rw [heatKernel, if_pos ht, heatKernel, if_pos hb]
  calc
    _ ≤ (Real.sqrt (2 * Real.pi * a))⁻¹ * Real.exp (-(x ^ 2) / (2 * b)) :=
      mul_le_mul hnorm hexp (by positivity) (by positivity)
    _ = _ := by field_simp

theorem continuousAt_heatKernel_variance {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun r : ℝ => heatKernel r x) t := by
  have h : ContinuousAt (fun r : ℝ =>
      (Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-(x ^ 2) / (2 * r))) t := by
    fun_prop (disch := positivity)
  exact h.congr ((eventually_gt_nhds ht).mono fun r hr => by simp [heatKernel, hr])

/-- Continuity of translated free heat kernels in spatial (L^1) at every
positive variance. -/
theorem tendsto_integral_abs_sub_heatKernel_variance {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Tendsto (fun r : ℝ => ∫ x, |heatKernel r (y - x) - heatKernel t (y - x)|)
      (𝓝 t) (𝓝 0) := by
  let C := Real.sqrt (2 * Real.pi * (2 * t)) / Real.sqrt (2 * Real.pi * (t / 2))
  have h₂ : 0 < 2 * t := by positivity
  have hhalf : 0 < t / 2 := by positivity
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := 𝓝 t)
    (F := fun r x => |heatKernel r (y - x) - heatKernel t (y - x)|)
    (f := fun _ : ℝ => 0)
    (fun x => C * heatKernel (2 * t) (y - x) + heatKernel t (y - x))
  simp only [integral_zero] at h
  apply h
  · filter_upwards [eventually_gt_nhds ht] with r hr
    have h₁ : Continuous (fun x : ℝ => heatKernel r (y - x)) :=
      (continuous_heatKernel hr).comp (by fun_prop)
    have h₂' : Continuous (fun x : ℝ => heatKernel t (y - x)) :=
      (continuous_heatKernel ht).comp (by fun_prop)
    exact ((h₁.sub h₂').abs).aestronglyMeasurable
  · filter_upwards [eventually_gt_nhds (show t / 2 < t by linarith),
      eventually_lt_nhds (show t < 2 * t by linarith)] with r hr hr'
    refine ae_of_all _ (fun x => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc
      _ ≤ heatKernel r (y - x) + heatKernel t (y - x) := by
        simpa only [abs_of_nonneg (heatKernel_nonneg _ _)] using
          abs_sub (heatKernel r (y - x)) (heatKernel t (y - x))
      _ ≤ _ := add_le_add_right (heatKernel_le_of_variance_mem hhalf hr.le hr'.le _) _
  · exact ((integrable_heatKernel_sub h₂ y).const_mul C).add (integrable_heatKernel_sub ht y)
  · exact ae_of_all _ (fun x => by
      have hn : Tendsto (fun r : ℝ => |heatKernel r (y - x) - heatKernel t (y - x)|)
          (𝓝 t) (𝓝 (|heatKernel t (y - x) - heatKernel t (y - x)|)) :=
        ((continuousAt_heatKernel_variance ht (y - x)).tendsto.sub tendsto_const_nhds).abs
      simpa only [sub_self, abs_zero] using hn)

theorem IsRegularizedPointSource.uniform_bound {q ε y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsRegularizedPointSource q ε y u) (hq : 0 ≤ q) (hε : 0 < ε)
    {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : u (s, x) ∈ Icc 0 (q * heatKernel ε 0) := by
  have hsε : 0 < s + ε := by positivity
  exact ⟨(hu.2 s hs x).1, (hu.2 s hs x).2.1.trans (mul_le_mul_of_nonneg_left
    ((heatKernel_le_at_zero hsε _).trans (heatKernel_zero_antitone hε (by linarith))) hq)⟩

/-- With positive lags, the difference of two regularizations is contracted
in (L^1), and its pointwise difference is bounded by the free heat smoothing
of the earlier (L^1) difference. -/
theorem IsRegularizedPointSource.compare_after {q ε δ y : ℝ} {u v : ℝ × ℝ → ℝ}
    (hu : IsRegularizedPointSource q ε y u) (hv : IsRegularizedPointSource q δ y v)
    (hq : 0 ≤ q) (hε : 0 < ε) (hδ : 0 < δ) {a s : ℝ} (ha : 0 ≤ a) (has : a < s) :
    ((∫ x, |u (s, x) - v (s, x)|) ≤ ∫ x, |u (a, x) - v (a, x)|) ∧
      ∀ x, |u (s, x) - v (s, x)| ≤
        heatKernel (s - a) 0 * ∫ z, |u (a, z) - v (a, z)| := by
  let f : ℝ → ℝ := fun x => u (a, x)
  let g : ℝ → ℝ := fun x => v (a, x)
  let M := max (q * heatKernel ε 0) (q * heatKernel δ 0)
  let R := max 1 M
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hf : Measurable f := hu.1.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable g := hv.1.comp (measurable_const.prodMk measurable_id)
  have hMf (x : ℝ) : |f x| ≤ M := by
    dsimp only [f]
    rw [abs_of_nonneg (hu.2 a ha x).1]
    exact (hu.uniform_bound hq hε ha x).2.trans (le_max_left _ _)
  have hMg (x : ℝ) : |g x| ≤ M := by
    dsimp only [g]
    rw [abs_of_nonneg (hv.2 a ha x).1]
    exact (hv.uniform_bound hq hδ ha x).2.trans (le_max_right _ _)
  have hBu (p : ℝ × ℝ) (hp : p ∈ Icc a s ×ˢ (univ : Set ℝ)) : u p ∈ Icc 0 R :=
    ⟨(hu.2 p.1 (ha.trans hp.1.1) p.2).1,
      (hu.uniform_bound hq hε (ha.trans hp.1.1) p.2).2.trans
        ((le_max_left _ _ : q * heatKernel ε 0 ≤ M).trans (le_max_right _ _))⟩
  have hBv (p : ℝ × ℝ) (hp : p ∈ Icc a s ×ˢ (univ : Set ℝ)) : v p ∈ Icc 0 R :=
    ⟨(hv.2 p.1 (ha.trans hp.1.1) p.2).1,
      (hv.uniform_bound hq hδ (ha.trans hp.1.1) p.2).2.trans
        ((le_max_right _ _ : q * heatKernel δ 0 ≤ M).trans (le_max_right _ _))⟩
  have hinit (r : ℝ) (hr : 0 < r) :
      Measurable (fun z => q * heatKernel r (z - y)) ∧
        ∀ z, |q * heatKernel r (z - y)| ≤ q * heatKernel r 0 := by
    refine ⟨((continuous_heatKernel hr).comp
      (show Continuous (fun z : ℝ => z - y) by fun_prop)).measurable.const_mul q, ?_⟩
    intro z
    rw [abs_of_nonneg (mul_nonneg hq (heatKernel_nonneg _ _))]
    exact mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr _) hq
  have hU (p : ℝ × ℝ) (hp : p ∈ Icc a s ×ˢ (univ : Set ℝ)) :
      u p = quadraticAbsorptionMap f u a p.1 p.2 :=
    quadraticAbsorption_restart (hinit ε hε).1 hu.1 ha hp.1.1 (hinit ε hε).2
      (fun r hr x => by rw [abs_of_nonneg (hu.2 r hr.1.le x).1]; exact
        (hu.uniform_bound hq hε hr.1.le x).2) (fun x => (hu.2 a ha x).2.2)
      (fun x => (hu.2 p.1 (ha.trans hp.1.1) x).2.2) p.2
  have hV (p : ℝ × ℝ) (hp : p ∈ Icc a s ×ˢ (univ : Set ℝ)) :
      v p = quadraticAbsorptionMap g v a p.1 p.2 :=
    quadraticAbsorption_restart (hinit δ hδ).1 hv.1 ha hp.1.1 (hinit δ hδ).2
      (fun r hr x => by rw [abs_of_nonneg (hv.2 r hr.1.le x).1]; exact
        (hv.uniform_bound hq hδ hr.1.le x).2) (fun x => (hv.2 a ha x).2.2)
      (fun x => (hv.2 p.1 (ha.trans hp.1.1) x).2.2) p.2
  have hfg : Integrable (fun x => f x - g x) :=
    (hu.integrable_slice hε ha).sub (hv.integrable_slice hδ ha)
  refine ⟨(quadraticAbsorption_l1_contraction hf hg hfg hu.1 hv.1 has.le hR hMf hMg
    hBu hBv hU hV ⟨has.le, le_rfl⟩).2, fun x => ?_⟩
  have hb := abs_heatFlow_le_L1 (sub_pos.mpr has) x hfg.abs
  simp only [abs_of_nonneg (abs_nonneg _)] at hb
  exact (abs_quadraticAbsorption_sub_le_heatFlow hf hg hu.1 hv.1 has.le hR hMf hMg
    hBu hBv hU hV s ⟨has.le, le_rfl⟩ x).trans ((le_abs_self _).trans hb)

end SBM
