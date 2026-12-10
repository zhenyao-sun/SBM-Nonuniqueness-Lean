import SBM.PointSourceMild
import SBM.KilledHeatBounds

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace SBM.SelectionFinitePointMild

open SBM

variable {ι : Type*} [Fintype ι]

/-- Free heat evolution of a finite family of atoms with the given masses. -/
noncomputable def finiteHeat (m z : ι → ℝ) (t x : ℝ) : ℝ :=
  ∑ i, m i * heatKernel t (x - z i)

theorem finiteHeat_nonneg {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (t x : ℝ) :
    0 ≤ finiteHeat m z t x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (heatKernel_nonneg _ _)

theorem finiteHeat_le_zero {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    finiteHeat m z t x ≤ (∑ i, m i) * heatKernel t 0 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (heatKernel_le_at_zero ht _) (hm i)

private theorem reverse_heat_shift (t x y : ℝ) :
    heatKernel t (x - y) = heatKernel t (y - x) := by
  rw [show x - y = -(y - x) by ring, heatKernel_neg]

theorem finiteHeat_measurable (m z : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    Measurable (finiteHeat m z t) :=
  Finset.measurable_sum _ fun i _ =>
    ((continuous_heatKernel ht).comp (continuous_id.sub continuous_const)).measurable.const_mul (m i)

theorem finiteHeat_integrable (m z : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (finiteHeat m z t) ∧ (∫ x, finiteHeat m z t x) = ∑ i, m i := by
  have h (i : ι) : Integrable (fun x => m i * heatKernel t (x - z i)) := by
    simpa only [reverse_heat_shift t _ (z i)] using (integrable_heatKernel_sub ht (z i)).const_mul (m i)
  refine ⟨integrable_finset_sum _ fun i _ => h i, ?_⟩
  unfold finiteHeat
  rw [integral_finset_sum _ fun i _ => h i]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [integral_const_mul, reverse_heat_shift t _ (z i), integral_heatKernel_sub ht, mul_one]

/-- The finite measure whose Gaussian smoothing is the free heat term. -/
noncomputable def finiteAtomicMeasure (m z : ι → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (m i) • Measure.dirac (z i)

theorem integral_heatKernel_finiteAtomicMeasure {m z : ι → ℝ}
    (hm : ∀ i, 0 ≤ m i) (t x : ℝ) :
    (∫ y, heatKernel t (x-y) ∂finiteAtomicMeasure m z) = finiteHeat m z t x := by
  unfold finiteAtomicMeasure finiteHeat
  have hi (i : ι) : Integrable (fun y => heatKernel t (x-y))
      (ENNReal.ofReal (m i) • Measure.dirac (z i)) :=
    (integrable_dirac (a := z i) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finset_sum_measure (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hm i), smul_eq_mul]

theorem heatFlow_finiteHeat (m z : ι → ℝ) {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) (x : ℝ) :
    heatFlow (finiteHeat m z ε) s x = finiteHeat m z (s + ε) x := by
  rcases hs.eq_or_lt with he | hs
  · subst s
    simp [heatFlow]
  rw [heatFlow, if_pos hs]
  unfold finiteHeat
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = m i * ∫ y, heatKernel s (x - y) * heatKernel ε (y - z i) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y => by ring)
      _ = _ := by rw [integral_heatKernel_mul_heatKernel hs hε]
  · intro i _
    simpa only [mul_left_comm (m i) (heatKernel s _)] using
      (integrable_heatKernel_mul_heatKernel hs hε x (z i)).const_mul (m i)

/-- A bounded physical absorption solution for Gaussian-smoothed
finite atomic initial data. -/
def IsRegularizedFinitePoints (m z : ι → ℝ) (ε : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  Measurable u ∧ ∀ s ≥ 0, ∀ x, 0 ≤ u (s,x) ∧ u (s,x) ≤ finiteHeat m z (s+ε) x ∧
    u (s,x) = quadraticAbsorptionMap (finiteHeat m z ε) u 0 s x

theorem exists_isRegularizedFinitePoints {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {ε : ℝ} (hε : 0 < ε) : ∃ u, IsRegularizedFinitePoints m z ε u := by
  obtain ⟨u, hu, he⟩ := exists_quadraticAbsorption_nonneg_global (finiteHeat_measurable m z hε)
    (a := 0) (fun x => ⟨finiteHeat_nonneg hm ε x, finiteHeat_le_zero hm hε x⟩)
  refine ⟨u, hu, fun s hs x => ?_⟩
  obtain ⟨hu', he'⟩ := he (s,x) ⟨hs, mem_univ _⟩
  refine ⟨hu'.1, ?_, he'⟩
  simpa only [sub_zero, heatFlow_finiteHeat m z hε hs] using
    (he'.le.trans (quadraticAbsorptionMap_le_heatFlow (finiteHeat m z ε) u 0 s x))

theorem IsRegularizedFinitePoints.integrable_slice {m z : ι → ℝ}
    {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : IsRegularizedFinitePoints m z ε u)
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x => u (s,x)) ∧ (∫ x, u (s,x)) ≤ ∑ i, m i := by
  obtain ⟨hF, hmass⟩ := finiteHeat_integrable m z (show 0 < s+ε by positivity)
  have hi : Integrable (fun x => u (s,x)) :=
    hF.mono' (hu.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (hu.2 s hs x).1).trans_le (hu.2 s hs x).2.1)
  exact ⟨hi, (integral_mono hi hF fun x => (hu.2 s hs x).2.1).trans_eq hmass⟩

theorem finiteHeat_kernel_zero_invSqrt {r : ℝ} (hr : 0 < r) :
    heatKernel r 0 = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt r)⁻¹ := by
  simp only [heatKernel, if_pos hr, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [Real.sqrt_mul (by positivity), mul_inv_rev, mul_comm]

private theorem regularized_absorb_mass {m z : ι → ℝ}
    {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : IsRegularizedFinitePoints m z ε u)
    {s : ℝ} (hs : 0 ≤ s) {B : ℝ} (hB : ∀ x, u (s,x) ≤ B) (hB₀ : 0 ≤ B) :
    Integrable (fun x => u (s,x)^2) ∧ (∫ x, u (s,x)^2) ≤ B * ∑ i, m i := by
  obtain ⟨hi, hU⟩ := hu.integrable_slice hε hs
  have hp (x : ℝ) : u (s,x)^2 ≤ B * u (s,x) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hB x) (hu.2 s hs x).1
  have hui := (hi.const_mul B).mono'
    ((hu.1.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hp x))
  refine ⟨hui, (integral_mono hui (hi.const_mul B) hp).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hU hB₀

/-- Uniform initial mass-loss estimate for all regularizing variances. -/
theorem IsRegularizedFinitePoints.l1_free_error {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : IsRegularizedFinitePoints m z ε u)
    {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, |u (s,x) - finiteHeat m z (s+ε) x|) ≤
      (∑ i, m i)^2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt s := by
  let M := ∑ i, m i
  let g := fun p : ℝ × ℝ => u p ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hm i
  have hf (r : ℝ) (hr : 0 ≤ r) (x : ℝ) : u (r,x) ≤ M * heatKernel ε 0 :=
    ((hu.2 r hr x).2.1.trans (finiteHeat_le_zero hm (by positivity) x)).trans
      (mul_le_mul_of_nonneg_left (heatKernel_zero_antitone hε (by linarith)) hM)
  have hI (r : ℝ) (hr : r ∈ Ioo 0 s) :
      Integrable (fun x => g (r,x)) ∧ (∫ x, g (r,x)) ≤ (M * heatKernel ε 0) * M :=
    regularized_absorb_mass hε hu hr.1.le (hf r hr.1.le) (mul_nonneg hM (heatKernel_nonneg _ _))
  have hg : Measurable g := hu.1.pow_const _
  have hD := integral_heatDuhamel_nonneg_eq hg (fun r hr => (hI r hr).1)
    (fun _ _ _ => sq_nonneg _) (fun r hr => (hI r hr).2)
  have he (x : ℝ) : |u (s,x) - finiteHeat m z (s+ε) x| = (1/2 : ℝ) * heatDuhamel g 0 s x := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hu.2 s hs x).2.1), (hu.2 s hs x).2.2, quadraticAbsorptionMap,
      sub_zero, heatFlow_finiteHeat m z hε hs]
    dsimp [g]
    ring
  let C := M^2 * (Real.sqrt (2 * Real.pi))⁻¹
  have hi := (integrableOn_invSqrt_pos hs).const_mul C
  have hb (r : ℝ) (hr : r ∈ Ioo 0 s) : (∫ x, g (r,x)) ≤ C * (Real.sqrt r)⁻¹ := by
    have hk (x : ℝ) : u (r,x) ≤ M * heatKernel r 0 :=
      ((hu.2 r hr.1.le x).2.1.trans (finiteHeat_le_zero hm (add_pos hr.1 hε) x)).trans
        (mul_le_mul_of_nonneg_left (heatKernel_zero_antitone hr.1 (by linarith)) hM)
    exact ((regularized_absorb_mass hε hu hr.1.le hk (mul_nonneg hM (heatKernel_nonneg _ _))).2).trans_eq
      (by rw [finiteHeat_kernel_zero_invSqrt hr.1]; dsimp [C]; ring)
  have hi' : IntegrableOn (fun r => ∫ x, g (r,x)) (Ioo 0 s) := by
    refine hi.mono' hg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
      (Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)).trans_le (hb r hr)
  simp_rw [he, integral_const_mul]
  rw [hD.2]
  refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on hi' hi measurableSet_Ioo hb) (by norm_num)).trans_eq ?_
  rw [integral_const_mul, integral_invSqrt_pos hs]
  dsimp [C, M]
  ring


theorem IsRegularizedFinitePoints.uniform_bound {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : IsRegularizedFinitePoints m z ε u)
    {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    u (s,x) ∈ Icc 0 ((∑ i, m i) * heatKernel ε 0) := by
  exact ⟨(hu.2 s hs x).1, ((hu.2 s hs x).2.1.trans (finiteHeat_le_zero hm (by positivity) x)).trans
    (mul_le_mul_of_nonneg_left (heatKernel_zero_antitone hε (by linarith))
      (Finset.sum_nonneg fun i _ => hm i))⟩

theorem IsRegularizedFinitePoints.restart {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {ε : ℝ} (hε : 0 < ε) {u : ℝ × ℝ → ℝ} (hu : IsRegularizedFinitePoints m z ε u)
    {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (x : ℝ) :
    u (s,x) = quadraticAbsorptionMap (fun y => u (a,y)) u a s x := by
  exact quadraticAbsorption_restart (finiteHeat_measurable m z hε) hu.1 ha has
    (fun y => by rw [abs_of_nonneg (finiteHeat_nonneg hm ε y)]; exact finiteHeat_le_zero hm hε y)
    (fun r hr y => by rw [abs_of_nonneg (hu.2 r hr.1.le y).1]; exact (hu.uniform_bound hm hε hr.1.le y).2)
    (fun y => (hu.2 a ha y).2.2) (fun y => (hu.2 s (ha.trans has) y).2.2) x

/-- Restarted quadratic absorption comparison applies also to
regularized solutions with different masses and regularizing variances. -/
theorem IsRegularizedFinitePoints.compare_after {m n z : ι → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {u v : ℝ × ℝ → ℝ}
    (hu : IsRegularizedFinitePoints m z ε u) (hv : IsRegularizedFinitePoints n z δ v)
    {a s : ℝ} (ha : 0 ≤ a) (has : a ≤ s) :
    (∀ x, |u (s,x)-v (s,x)| ≤ heatFlow (fun y => |u (a,y)-v (a,y)|) (s-a) x) ∧
      (∫ x, |u (s,x)-v (s,x)|) ≤ ∫ x, |u (a,x)-v (a,x)| := by
  let f := fun x => u (a,x)
  let g := fun x => v (a,x)
  let R := max 1 (max ((∑ i, m i)*heatKernel ε 0) ((∑ i, n i)*heatKernel δ 0))
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hf : Measurable f := hu.1.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable g := hv.1.comp (measurable_const.prodMk measurable_id)
  have hBu (p : ℝ × ℝ) (hp : p ∈ Icc a s ×ˢ (univ : Set ℝ)) : u p ∈ Icc 0 R := by
    have h := hu.uniform_bound hm hε (ha.trans hp.1.1) p.2
    exact ⟨h.1, h.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hBv (p : ℝ × ℝ) (hp : p ∈ Icc a s ×ˢ (univ : Set ℝ)) : v p ∈ Icc 0 R := by
    have h := hv.uniform_bound hn hδ (ha.trans hp.1.1) p.2
    exact ⟨h.1, h.2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hfu (x : ℝ) : |f x| ≤ R := by
    have h := hBu (a,x) ⟨⟨le_rfl, has⟩, mem_univ _⟩
    exact (abs_of_nonneg h.1).trans_le h.2
  have hgv (x : ℝ) : |g x| ≤ R := by
    have h := hBv (a,x) ⟨⟨le_rfl, has⟩, mem_univ _⟩
    exact (abs_of_nonneg h.1).trans_le h.2
  have hU (p : ℝ × ℝ) (hp : p ∈ Icc a s ×ˢ (univ : Set ℝ)) :
      u p = quadraticAbsorptionMap f u a p.1 p.2 := hu.restart hm hε ha hp.1.1 p.2
  have hV (p : ℝ × ℝ) (hp : p ∈ Icc a s ×ˢ (univ : Set ℝ)) :
      v p = quadraticAbsorptionMap g v a p.1 p.2 := hv.restart hn hδ ha hp.1.1 p.2
  exact ⟨abs_quadraticAbsorption_sub_le_heatFlow hf hg hu.1 hv.1 has hR hfu hgv hBu hBv hU hV
      s ⟨has, le_rfl⟩,
    (quadraticAbsorption_l1_contraction hf hg ((hu.integrable_slice hε ha).1.sub
      (hv.integrable_slice hδ ha).1) hu.1 hv.1 has hR hfu hgv hBu hBv hU hV ⟨has, le_rfl⟩).2⟩


private theorem tendsto_finiteHeat_l1 {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => ∫ x, |finiteHeat m z (a+ε) x - finiteHeat m z a x|) (𝓝 0) (𝓝 0) := by
  let H (ε : ℝ) (i : ι) := ∫ x, |heatKernel (a+ε) (z i-x) - heatKernel a (z i-x)|
  have htime : Tendsto (fun ε : ℝ => a+ε) (𝓝 0) (𝓝 a) := by
    have hc : Continuous (fun ε : ℝ => a+ε) := by fun_prop
    simpa only [add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hlim (i : ι) : Tendsto (fun ε => m i * H ε i) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_integral_abs_sub_heatKernel_variance ha (z i)).comp
      htime).const_mul (m i)
  have hsum : Tendsto (fun ε => ∑ i, m i * H ε i) (𝓝 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ fun i _ => hlim i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [htime.eventually (eventually_gt_nhds ha)] with ε hε
  let g (i : ι) (x : ℝ) := m i * |heatKernel (a+ε) (z i-x) - heatKernel a (z i-x)|
  have hg (i : ι) : Integrable (g i) :=
    (((integrable_heatKernel_sub hε (z i)).sub (integrable_heatKernel_sub ha (z i))).abs).const_mul _
  have hi := ((finiteHeat_integrable m z hε).1.sub (finiteHeat_integrable m z ha).1).abs
  calc
    _ ≤ ∫ x, ∑ i, g i x := integral_mono hi
      (integrable_finset_sum _ fun i _ => hg i) fun x => by
        unfold finiteHeat
        change |(∑ i, m i * heatKernel (a+ε) (x-z i)) -
          (∑ i, m i * heatKernel a (x-z i))| ≤ _
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hm i), reverse_heat_shift (a+ε) x (z i),
          reverse_heat_shift a x (z i)]
    _ = _ := by rw [integral_finset_sum _ fun i _ => hg i]; simp only [g, H, integral_const_mul]

private theorem l1_triangle {f g h : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ x, |f x-h x|) ≤ (∫ x, |f x-g x|) + ∫ x, |g x-h x| := by
  have h₁ : Integrable (fun x => |f x-g x|) := (hf.sub hg).abs
  have h₂ : Integrable (fun x => |g x-h x|) := (hg.sub hh).abs
  calc
    _ ≤ ∫ x, (|f x-g x| + |g x-h x|) :=
      integral_mono (hf.sub hh).abs (h₁.add h₂)
        (fun x => by simpa only [sub_add_sub_cancel] using abs_add_le (f x-g x) (g x-h x))
    _ = _ := integral_add h₁ h₂

/-- Finite atomic initial measures admit a uniform-in-variance
Cauchy estimate at each fixed positive time in (L^1). -/
theorem regularizedFinitePoints_l1_cauchy {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {s : ℝ} (hs : 0 < s) {e : ℝ} (he : 0 < e) :
    ∃ η > (0 : ℝ), ∀ {ε δ : ℝ} {u v : ℝ × ℝ → ℝ}, 0 < ε → ε < η → 0 < δ → δ < η →
      IsRegularizedFinitePoints m z ε u → IsRegularizedFinitePoints m z δ v →
      (∫ x, |u (s,x)-v (s,x)|) < e := by
  let C := (∑ i, m i)^2 * (Real.sqrt (2 * Real.pi))⁻¹
  have hc : Continuous (fun a => C * Real.sqrt a) := by fun_prop
  have hsmall : ∀ᶠ a : ℝ in 𝓝 0, C * Real.sqrt a < e/4 :=
    hc.continuousAt.eventually (eventually_lt_nhds (by simpa only [Real.sqrt_zero, mul_zero] using
      (show 0 < e/4 by positivity)))
  have hchoose : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < s ∧ C * Real.sqrt a < e/4 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds,
      hsmall.filter_mono nhdsWithin_le_nhds] with a h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨a, ha, has, ha'⟩ := hchoose.exists
  have hnear := (tendsto_finiteHeat_l1 (m := m) (z := z) hm ha).eventually_lt_const
    (show 0 < e/4 by positivity)
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hreg (ε : ℝ) (hε : 0 < ε) (hεη : ε < η) :
      (∫ x, |finiteHeat m z (a+ε) x - finiteHeat m z a x|) < e/4 :=
    hη' ε (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε] using hεη)
  refine ⟨η, hη, ?_⟩
  intro ε δ u v hε hεη hδ hδη hu hv
  have hUi := (hu.integrable_slice hε ha.le).1
  have hVi := (hv.integrable_slice hδ ha.le).1
  have hGi := (finiteHeat_integrable m z ha).1
  have hu' : (∫ x, |u (a,x) - finiteHeat m z a x|) < e/2 :=
    (l1_triangle hUi (finiteHeat_integrable m z (add_pos ha hε)).1 hGi).trans_lt
      (by linarith [hu.l1_free_error hm hε ha.le, hreg ε hε hεη])
  have hv' : (∫ x, |v (a,x) - finiteHeat m z a x|) < e/2 :=
    (l1_triangle hVi (finiteHeat_integrable m z (add_pos ha hδ)).1 hGi).trans_lt
      (by linarith [hv.l1_free_error hm hδ ha.le, hreg δ hδ hδη])
  exact (hu.compare_after hm hm hε hδ hv ha.le has.le).2.trans_lt (by
    have h := l1_triangle hUi hGi hVi
    simp_rw [abs_sub_comm (finiteHeat m z a _)] at h
    linarith)

theorem regularizedFinitePoints_uniform_cauchy {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {s : ℝ} (hs : 0 < s) {e : ℝ} (he : 0 < e) :
    ∃ η > (0 : ℝ), ∀ {ε δ : ℝ} {u v : ℝ × ℝ → ℝ}, 0 < ε → ε < η → 0 < δ → δ < η →
      IsRegularizedFinitePoints m z ε u → IsRegularizedFinitePoints m z δ v →
      ∀ x, |u (s,x)-v (s,x)| < e := by
  let H := heatKernel (s-s/2) 0
  have hH : 0 < H := heatKernel_pos (by linarith) _
  obtain ⟨η, hη, hh⟩ := regularizedFinitePoints_l1_cauchy (m := m) (z := z)
    hm (s := s/2) (by positivity) (show 0 < e/H by positivity)
  refine ⟨η, hη, ?_⟩
  intro ε δ u v hε hεη hδ hδη hu hv x
  have hs' : 0 < s-s/2 := by linarith
  have hi : Integrable (fun x => u (s/2,x) - v (s/2,x)) :=
    (hu.integrable_slice hε (by positivity : 0 ≤ s/2)).1.sub
      (hv.integrable_slice hδ (by positivity : 0 ≤ s/2)).1
  have hc := (hu.compare_after hm hm hε hδ hv (a := s/2) (s := s) (by positivity) (by linarith)).1 x
  have hb := abs_heatFlow_le_L1 hs' x hi.abs
  simp only [abs_abs] at hb
  refine (hc.trans ((le_abs_self _).trans hb)).trans_lt ?_
  change H * (∫ y, |u (s/2,y) - v (s/2,y)|) < e
  rw [mul_comm H]
  exact (lt_div_iff₀ hH).mp (hh hε hεη hδ hδη hu hv)


/-- Gaussian convolution bounds a signed source with a finite atomic
heat envelope. Both integrals in the Duhamel expression are justified. -/
theorem finiteHeat_source_integrable {m z : ι → ℝ}
    {ε s : ℝ} (hε : 0 ≤ ε) {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    {b : ℝ → ℝ} (hb : IntegrableOn b (Ioo 0 s))
    (hbound : ∀ r ∈ Ioo 0 s, ∀ x, |g (r,x)| ≤ b r * finiteHeat m z (r+ε) x) (x : ℝ) :
    (∀ r ∈ Ioo 0 s, Integrable (fun y => heatKernel (s-r) (x-y) * g (r,y))) ∧
      IntegrableOn (fun r => heatFlow (fun y => g (r,y)) (s-r) x) (Ioo 0 s) ∧
      ∀ r ∈ Ioo 0 s, |heatFlow (fun y => g (r,y)) (s-r) x| ≤ b r * finiteHeat m z (s+ε) x := by
  have hsec (r : ℝ) (hr : r ∈ Ioo 0 s) :
      Integrable (fun y => heatKernel (s-r) (x-y) * g (r,y)) ∧
      |heatFlow (fun y => g (r,y)) (s-r) x| ≤ b r * finiteHeat m z (s+ε) x := by
    have hlag : 0 < s-r := sub_pos.mpr hr.2
    have hpos : 0 < r+ε := add_pos_of_pos_of_nonneg hr.1 hε
    let F := fun y => heatKernel (s-r) (x-y) * finiteHeat m z (r+ε) y
    have hF : Integrable F := by
      have hsum (i : ι) : Integrable (fun y =>
          m i * (heatKernel (s-r) (x-y) * heatKernel (r+ε) (y-z i))) :=
        (integrable_heatKernel_mul_heatKernel hlag hpos x (z i)).const_mul _
      refine (integrable_finset_sum Finset.univ (fun i _ => hsum i)).congr (ae_of_all _ fun y => ?_)
      dsimp only [F, finiteHeat]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hFi := hF.const_mul (b r)
    have hmeas : Measurable (fun y => heatKernel (s-r) (x-y) * g (r,y)) :=
      ((continuous_heatKernel hlag).comp (continuous_const.sub continuous_id)).measurable.mul
        (hg.comp (measurable_const.prodMk measurable_id))
    have hp (y : ℝ) : |heatKernel (s-r) (x-y) * g (r,y)| ≤ b r * F y := by
      rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_left (hbound r hr y) (heatKernel_nonneg _ _)).trans_eq
        (by dsimp [F]; ring)
    have hi := hFi.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hp y))
    refine ⟨hi, ?_⟩
    rw [heatFlow, if_pos hlag]
    calc
      _ ≤ ∫ y, |heatKernel (s-r) (x-y) * g (r,y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, b r * F y := integral_mono hi.abs hFi hp
      _ = _ := by
        rw [integral_const_mul, ← show heatFlow (finiteHeat m z (r+ε)) (s-r) x = ∫ y, F y
          from if_pos hlag, heatFlow_finiteHeat m z hpos hlag.le]
        ring_nf
  refine ⟨fun r hr => (hsec r hr).1, ?_, fun r hr => (hsec r hr).2⟩
  refine (hb.mul_const (finiteHeat m z (s+ε) x)).mono' ?_ ?_
  · exact ((measurable_heatFlow_source_varying hg s).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
      (Real.norm_eq_abs _).trans_le (hsec r hr).2


private theorem regularized_squares_tendsto {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) {U : ℕ → ℝ × ℝ → ℝ}
    (hU : ∀ n, IsRegularizedFinitePoints m z (ε n) (U n))
    {u : ℝ × ℝ → ℝ}
    (hlim : ∀ r > 0, ∀ y, Tendsto (fun n => U n (r,y)) atTop (𝓝 (u (r,y))))
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Tendsto (fun n => heatDuhamel (fun p => U n p^2) 0 s x) atTop
      (𝓝 (heatDuhamel (fun p => u p^2) 0 s x)) := by
  let M := ∑ i, m i
  let C := M * (Real.sqrt (2 * Real.pi))⁻¹
  let B := C * (M * heatKernel s 0)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hm i
  have hC : 0 ≤ C := mul_nonneg hM (by positivity)
  have hbound (n : ℕ) {r : ℝ} (hr : 0 < r) (y : ℝ) :
      U n (r,y) ≤ C * (Real.sqrt r)⁻¹ := by
    dsimp only [C]
    rw [mul_assoc, ← finiteHeat_kernel_zero_invSqrt hr]
    exact (((hU n).2 r hr.le y).2.1.trans (finiteHeat_le_zero hm (add_pos hr (hε n)) y)).trans
      (mul_le_mul_of_nonneg_left (heatKernel_zero_antitone hr (by linarith [hε n])) hM)
  unfold heatDuhamel
  apply tendsto_integral_of_dominated_convergence (fun r => B * (Real.sqrt r)⁻¹)
  · intro n
    exact ((measurable_heatFlow_source_varying ((hU n).1.pow_const 2) s).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact (integrableOn_invSqrt_pos hs.le).const_mul B
  · intro n
    have h := finiteHeat_source_integrable (hε n).le ((hU n).1.pow_const 2)
      ((integrableOn_invSqrt_pos hs.le).const_mul C)
      (fun r hr y => by
        rw [abs_of_nonneg (sq_nonneg _), pow_two]
        exact mul_le_mul (hbound n hr.1 y) ((hU n).2 r hr.1.le y).2.1 ((hU n).2 r hr.1.le y).1
          (mul_nonneg hC (inv_nonneg.mpr (Real.sqrt_nonneg _)))) x
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs]
    exact (h.2.2 r hr).trans
      ((mul_le_mul_of_nonneg_left ((finiteHeat_le_zero hm (add_pos hs (hε n)) x).trans
        (mul_le_mul_of_nonneg_left (heatKernel_zero_antitone hs (by linarith [hε n])) hM))
        (mul_nonneg hC (inv_nonneg.mpr (Real.sqrt_nonneg _)))).trans_eq (by dsimp [B]; ring))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hlag : 0 < s-r := sub_pos.mpr hr.2
    simp only [heatFlow, if_pos hlag]
    let R := (C * (Real.sqrt r)⁻¹)^2
    apply tendsto_integral_of_dominated_convergence (fun y => R * heatKernel (s-r) (x-y))
    · intro n
      exact (((continuous_heatKernel hlag).comp (continuous_const.sub continuous_id)).measurable.mul
        (((hU n).1.comp (measurable_const.prodMk measurable_id)).pow_const _)).aestronglyMeasurable
    · exact (integrable_heatKernel_sub hlag x).const_mul _
    · exact fun n => ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (sq_nonneg _)), mul_comm R]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((hU n).2 r hr.1.le y).1
          (hbound n hr.1 y) 2) (heatKernel_nonneg _ _)
    · exact ae_of_all _ fun y => ((hlim r hr.1 y).pow 2).const_mul _

/-- The finite atomic absorption flow with its actual time-zero free
term, and its approximation by all fine Gaussian regularizations. -/
def IsFinitePointLimit (m z : ι → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  Measurable u ∧
    (∀ s > 0, ∀ x, 0 ≤ u (s,x) ∧ u (s,x) ≤ finiteHeat m z s x ∧
      u (s,x) = finiteHeat m z s x - (1/2 : ℝ) * heatDuhamel (fun p => u p^2) 0 s x) ∧
    ∀ s > 0, ∀ e > 0, ∃ η > (0 : ℝ), ∀ {ε : ℝ} {v : ℝ × ℝ → ℝ},
      0 < ε → ε < η → IsRegularizedFinitePoints m z ε v → ∀ x, |v (s,x)-u (s,x)| < e

theorem IsFinitePointLimit.integrable_slice {m z : ι → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsFinitePointLimit m z u) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => u (s,x)) :=
  (finiteHeat_integrable m z hs).1.mono'
    (hu.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hu.2.1 s hs x).1).trans_le (hu.2.1 s hs x).2.1)

theorem IsFinitePointLimit.tendsto_of_sequence {m z : ι → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsFinitePointLimit m z u) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) {U : ℕ → ℝ × ℝ → ℝ}
    (hU : ∀ n, IsRegularizedFinitePoints m z (ε n) (U n)) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Tendsto (fun n => U n (s,x)) atTop (𝓝 (u (s,x))) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨η, hη, hh⟩ := hu.2.2 s hs e he
  exact (hε₀.eventually_lt_const hη).mono fun n hn => by
    simpa only [Real.dist_eq] using hh (hε n) hn (hU n) x

/-- Construct the nonlinear finite-measure potential from bounded
Gaussian initial data, and pass the squared Duhamel term to the limit. -/
theorem exists_isFinitePointLimit {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) :
    ∃ u, IsFinitePointLimit m z u := by
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose W hW using fun n => exists_isRegularizedFinitePoints (m := m) (z := z) hm (hε n)
  let V (n : ℕ) := {p : ℝ × ℝ | 0 < p.1}.indicator (W n)
  have hVm (n : ℕ) : Measurable (V n) :=
    (hW n).1.indicator (measurableSet_lt measurable_const measurable_fst)
  have hV (n : ℕ) (p : ℝ × ℝ) (hp : 0 < p.1) : V n p = W n p :=
    indicator_of_mem (show p ∈ {p : ℝ × ℝ | 0 < p.1} from hp) _
  have hlim (p : ℝ × ℝ) : ∃ w : ℝ, Tendsto (fun n => V n p) atTop (𝓝 w) := by
    by_cases hp : 0 < p.1
    · apply cauchySeq_tendsto_of_complete
      refine Metric.cauchySeq_iff.mpr fun e he => ?_
      obtain ⟨η, hη, hh⟩ := regularizedFinitePoints_uniform_cauchy (m := m) (z := z) hm hp he
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hε₀.eventually_lt_const hη)
      exact ⟨N, fun n hn k hk => by
        rw [Real.dist_eq, hV n p hp, hV k p hp]
        exact hh (hε n) (hN n hn) (hε k) (hN k hk) (hW n) (hW k) p.2⟩
    · refine ⟨0, ?_⟩
      simp [V, indicator_of_notMem (show p ∉ {p : ℝ × ℝ | 0 < p.1} from hp)]
  choose u hu using hlim
  have hU (s : ℝ) (hs : 0 < s) (x : ℝ) : Tendsto (fun n => W n (s,x)) atTop (𝓝 (u (s,x))) :=
    (hu (s,x)).congr' (Eventually.of_forall fun n => hV n (s,x) hs)
  refine ⟨u, measurable_of_tendsto_metrizable hVm (tendsto_pi_nhds.mpr hu), ?_, ?_⟩
  · intro s hs x
    have harg : Tendsto (fun n => s + ε n) atTop (𝓝 s) := by
      simpa only [add_zero] using tendsto_const_nhds.add hε₀ (a := s)
    have hG : Tendsto (fun n => finiteHeat m z (s+ε n) x) atTop (𝓝 (finiteHeat m z s x)) :=
      tendsto_finset_sum Finset.univ fun i _ =>
        ((continuousAt_heatKernel_variance hs (x-z i)).tendsto.comp harg).const_mul (m i)
    refine ⟨ge_of_tendsto' (hU s hs x) (fun n => ((hW n).2 s hs.le x).1),
      le_of_tendsto_of_tendsto' (hU s hs x) hG (fun n => ((hW n).2 s hs.le x).2.1), ?_⟩
    have he (n : ℕ) : W n (s,x) = finiteHeat m z (s+ε n) x -
        (1/2 : ℝ) * heatDuhamel (fun p => W n p^2) 0 s x := by
      rw [((hW n).2 s hs.le x).2.2, quadraticAbsorptionMap, sub_zero, heatFlow_finiteHeat m z (hε n) hs.le]
    have hT := hG.sub ((regularized_squares_tendsto hm hε hW hU hs x).const_mul (1/2 : ℝ))
    exact tendsto_nhds_unique (hU s hs x) (hT.congr' (Eventually.of_forall fun n => (he n).symm))
  · intro s hs e he
    obtain ⟨η, hη, hh⟩ := regularizedFinitePoints_uniform_cauchy (m := m) (z := z) hm hs (half_pos he)
    refine ⟨η, hη, ?_⟩
    intro δ v hδ hδη hv x
    have hlim' := (tendsto_const_nhds.sub (hU s hs x) (a := v (s,x))).abs
    refine (le_of_tendsto hlim' ((hε₀.eventually_lt_const hη).mono
      (fun n hn => (hh hδ hδη (hε n) hn hv (hW n) x).le))).trans_lt (half_lt_self he)


/-- Nonnegative ordering in the initial atomic masses persists
through the Gaussian-regularized nonlinear flow. -/
theorem IsRegularizedFinitePoints.mono_mass {m n z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hmn : ∀ i, m i ≤ n i) {ε : ℝ} (hε : 0 < ε) {u v : ℝ × ℝ → ℝ}
    (hu : IsRegularizedFinitePoints m z ε u) (hv : IsRegularizedFinitePoints n z ε v)
    {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : u (s,x) ≤ v (s,x) := by
  have hn : ∀ i, 0 ≤ n i := fun i => (hm i).trans (hmn i)
  let f := fun x => finiteHeat n z ε x - finiteHeat m z ε x
  let w := fun p => v p - u p
  let c := fun p => (u p+v p)/2
  let M := (∑ i, m i)*heatKernel ε 0
  let N := (∑ i, n i)*heatKernel ε 0
  let L := 1+M+N
  have hM : 0 ≤ M := mul_nonneg (Finset.sum_nonneg fun i _ => hm i) (heatKernel_nonneg _ _)
  have hN : 0 ≤ N := mul_nonneg (Finset.sum_nonneg fun i _ => hn i) (heatKernel_nonneg _ _)
  have hf : Measurable f := (finiteHeat_measurable n z hε).sub (finiteHeat_measurable m z hε)
  have hf₀ (x : ℝ) : 0 ≤ f x := sub_nonneg.mpr <|
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmn i) (heatKernel_nonneg _ _)
  have hfB (x : ℝ) : |f x| ≤ N := by
    rw [abs_of_nonneg (hf₀ x)]
    exact (sub_le_self _ (finiteHeat_nonneg hm ε x)).trans (finiteHeat_le_zero hn hε x)
  have hwB (r : ℝ) (hr : r ∈ Icc 0 s) (y : ℝ) : |w (r,y)| ≤ M+N := by
    have hu' := hu.uniform_bound hm hε hr.1 y
    have hv' := hv.uniform_bound hn hε hr.1 y
    exact abs_le.mpr ⟨by dsimp [w]; linarith [hu'.2, hv'.1], by dsimp [w]; linarith [hv'.2, hu'.1]⟩
  have hc (r : ℝ) (hr : r ∈ Ioo 0 s) (y : ℝ) : c (r,y) ∈ Icc 0 L := by
    have hu' := hu.uniform_bound hm hε hr.1.le y
    have hv' := hv.uniform_bound hn hε hr.1.le y
    exact ⟨by dsimp [c]; linarith [hu'.1, hv'.1], by dsimp [c,L]; linarith [hu'.2, hv'.2]⟩
  have hEq (r : ℝ) (hr : r ∈ Icc 0 s) (y : ℝ) :
      w (r,y) = heatFlow f (r-0) y + heatDuhamel (fun p => -(c p * w p)) 0 r y := by
    have hS₁ (a : ℝ) (ha : a ∈ Ioo 0 r) (z' : ℝ) : |v (a,z')^2| ≤ N^2 := by
      have h := hv.uniform_bound hn hε ha.1.le z'
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ h.1 h.2 _
    have hS₂ (a : ℝ) (ha : a ∈ Ioo 0 r) (z' : ℝ) : |u (a,z')^2| ≤ M^2 := by
      have h := hu.uniform_bound hm hε ha.1.le z'
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ h.1 h.2 _
    have he : (fun p => -(c p * w p)) = fun p => -(1/2 : ℝ) * (v p^2-u p^2) := by
      ext p
      dsimp [c,w]
      ring
    have hF : heatFlow f (r-0) y =
        heatFlow (finiteHeat n z ε) (r-0) y - heatFlow (finiteHeat m z ε) (r-0) y := by
      have h := heatFlow_add_bounded (finiteHeat_measurable n z hε) (finiteHeat_measurable m z hε).neg
        (fun x => by rw [abs_of_nonneg (finiteHeat_nonneg hn ε x)]; exact finiteHeat_le_zero hn hε x)
        (fun x => by rw [abs_neg, abs_of_nonneg (finiteHeat_nonneg hm ε x)]; exact finiteHeat_le_zero hm hε x)
        (r-0) y
      have hneg : heatFlow (fun x => -finiteHeat m z ε x) (r-0) y = -heatFlow (finiteHeat m z ε) (r-0) y := by
        simpa only [Pi.neg_apply, neg_one_mul] using heatFlow_const_mul (finiteHeat m z ε) (-1) (r-0) y
      rw [hneg] at h
      simpa only [f, sub_eq_add_neg, Pi.neg_apply] using h
    dsimp only [w]
    rw [(hv.2 r hr.1 y).2.2, (hu.2 r hr.1 y).2.2, hF, he, heatDuhamel_const_mul,
      heatDuhamel_sub_bounded (hv.1.pow_const 2) (hu.1.pow_const 2) hS₁ hS₂]
    unfold quadraticAbsorptionMap
    ring
  have hL : 0 < L := by dsimp [L]; positivity
  have h := mildHeat_killing_sandwich hf hf₀ (hv.1.sub hu.1) ((hu.1.add hv.1).div_const 2)
    hs hL hfB hwB hc hEq s ⟨hs, le_rfl⟩ x
  exact sub_nonneg.mp ((mul_nonneg (Real.exp_pos _).le (heatFlow_nonneg_of_nonneg hf₀ _ _)).trans h.1)

theorem IsFinitePointLimit.mono_mass {m n z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hmn : ∀ i, m i ≤ n i) {u v : ℝ × ℝ → ℝ}
    (hu : IsFinitePointLimit m z u) (hv : IsFinitePointLimit n z v)
    {s : ℝ} (hs : 0 < s) (x : ℝ) : u (s,x) ≤ v (s,x) := by
  have hn : ∀ i, 0 ≤ n i := fun i => (hm i).trans (hmn i)
  let ε (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hU using fun k => exists_isRegularizedFinitePoints (m := m) (z := z) hm (hε k)
  choose V hV using fun k => exists_isRegularizedFinitePoints (m := n) (z := z) hn (hε k)
  exact le_of_tendsto_of_tendsto' (hu.tendsto_of_sequence hε hε₀ hU hs x)
    (hv.tendsto_of_sequence hε hε₀ hV hs x)
    (fun k => (hU k).mono_mass hm hmn (hε k) (hV k) hs.le x)

end SBM.SelectionFinitePointMild
