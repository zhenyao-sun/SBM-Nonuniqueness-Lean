import SBM.PointSourceApproximation

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

private theorem heatKernel_eq_reverse_shift (t x y : ℝ) :
    heatKernel t (x - y) = heatKernel t (y - x) := by
  rw [show x - y = -(y - x) by ring, heatKernel_neg]

private theorem integrable_gauss_shift_mul {a : ℝ} (ha : 0 < a) (q y : ℝ) :
    Integrable (fun x => q * heatKernel a (x - y)) := by
  simpa only [heatKernel_eq_reverse_shift a] using (integrable_heatKernel_sub ha y).const_mul q

private theorem integral_abs_distance_triangle {f g h : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ x, |f x - h x|) ≤ (∫ x, |f x - g x|) + ∫ x, |g x - h x| := by
  have hi : Integrable (fun x => |f x - g x|) := (hf.sub hg).abs
  have hj : Integrable (fun x => |g x - h x|) := (hg.sub hh).abs
  rw [← integral_add hi hj]
  exact integral_mono (hf.sub hh).abs (hi.add hj)
    (fun x => by simpa only [sub_add_sub_cancel] using abs_add_le (f x - g x) (g x - h x))

private theorem tendsto_free_regularization_l1 {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (y : ℝ) :
    Tendsto (fun ε : ℝ => ∫ x, |q * heatKernel (a + ε) (x - y) - q * heatKernel a (x - y)|)
      (𝓝 0) (𝓝 0) := by
  have harg : Tendsto (fun r : ℝ => a + r) (𝓝 0) (𝓝 a) := by
    have h : Continuous (fun r : ℝ => a + r) := by fun_prop
    simpa only [add_zero] using (h.continuousAt (x := (0 : ℝ))).tendsto
  have he (r : ℝ) : (∫ x, |q * heatKernel (a + r) (x - y) - q * heatKernel a (x - y)|) =
      q * ∫ x, |heatKernel (a + r) (y - x) - heatKernel a (y - x)| := by
    simp_rw [heatKernel_eq_reverse_shift (a + r) _ y, heatKernel_eq_reverse_shift a _ y,
      ← mul_sub, abs_mul, abs_of_nonneg hq, integral_const_mul]
  simp_rw [he]
  simpa only [mul_zero] using (tendsto_integral_abs_sub_heatKernel_variance ha y).comp
    harg |>.const_mul q

/-- Arbitrary Gaussian regularizations are Cauchy in (L^1) at each fixed
positive time. The earlier comparison time is chosen before the regularizing
variances go to zero. -/
theorem regularizedPointSource_l1_cauchy {q : ℝ} (hq : 0 ≤ q) (y : ℝ) {s : ℝ} (hs : 0 < s)
    {e : ℝ} (he : 0 < e) :
    ∃ η > (0 : ℝ), ∀ {ε δ : ℝ} {u v : ℝ × ℝ → ℝ}, 0 < ε → ε < η → 0 < δ → δ < η →
      IsRegularizedPointSource q ε y u → IsRegularizedPointSource q δ y v →
        (∫ x, |u (s, x) - v (s, x)|) < e := by
  let P := q ^ 2 * pointSourceL1Constant
  have hzero : ∀ᶠ a : ℝ in 𝓝 0, 2 * P * Real.sqrt a < e / 2 := by
    have h : Continuous (fun a : ℝ => 2 * P * Real.sqrt a) := by fun_prop
    exact h.continuousAt.eventually (eventually_lt_nhds (by simpa using (show 0 < e / 2 by positivity)))
  have hchoose : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < s ∧ 2 * P * Real.sqrt a < e / 2 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds,
      hzero.filter_mono nhdsWithin_le_nhds] with a h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨a, ha, has, hsmall⟩ := hchoose.exists
  have hearly := Metric.tendsto_nhds.mp (tendsto_free_regularization_l1 ha hq y) (e / 4) (by positivity)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.mp hearly
  have hb (r : ℝ) (hr : 0 < r) (hrη : r < η) :
      (∫ x, |q * heatKernel (a + r) (x - y) - q * heatKernel a (x - y)|) < e / 4 := by
    have hrb : r ∈ Metric.ball (0 : ℝ) η := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr] using hrη
    have h := hball r hrb
    have h₀ : 0 ≤ ∫ x, |q * heatKernel (a + r) (x - y) - q * heatKernel a (x - y)| :=
      integral_nonneg (fun _ => abs_nonneg _)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg h₀] using h
  refine ⟨η, hη, ?_⟩
  intro ε δ u v hε hεη hδ hδη hu hv
  let f : ℝ → ℝ := fun x => q * heatKernel a (x - y)
  let fε : ℝ → ℝ := fun x => q * heatKernel (a + ε) (x - y)
  let fδ : ℝ → ℝ := fun x => q * heatKernel (a + δ) (x - y)
  have hf : Integrable f := integrable_gauss_shift_mul ha q y
  have hfε : Integrable fε := integrable_gauss_shift_mul (by positivity) q y
  have hfδ : Integrable fδ := integrable_gauss_shift_mul (by positivity) q y
  have hu₁ := hu.integrable_slice hε ha.le
  have hv₁ := hv.integrable_slice hδ ha.le
  have hU : (∫ x, |u (a, x) - f x|) < P * Real.sqrt a + e / 4 :=
    (integral_abs_distance_triangle hu₁ hfε hf).trans_lt
      (add_lt_add_of_le_of_lt (hu.l1_free_error hε ha.le) (hb ε hε hεη))
  have hV : (∫ x, |v (a, x) - f x|) < P * Real.sqrt a + e / 4 :=
    (integral_abs_distance_triangle hv₁ hfδ hf).trans_lt
      (add_lt_add_of_le_of_lt (hv.l1_free_error hδ ha.le) (hb δ hδ hδη))
  calc
    _ ≤ ∫ x, |u (a, x) - v (a, x)| := (hu.compare_after hv hq hε hδ ha.le has).1
    _ ≤ (∫ x, |u (a, x) - f x|) + ∫ x, |v (a, x) - f x| := by
      simpa only [abs_sub_comm (f _)] using integral_abs_distance_triangle hu₁ hf hv₁
    _ < _ := by linarith

/-- Heat smoothing upgrades the earlier (L^1) estimate to uniform spatial
Cauchy convergence at each positive time. -/
theorem regularizedPointSource_uniform_cauchy {q : ℝ} (hq : 0 ≤ q) (y : ℝ) {s : ℝ}
    (hs : 0 < s) {e : ℝ} (he : 0 < e) :
    ∃ η > (0 : ℝ), ∀ {ε δ : ℝ} {u v : ℝ × ℝ → ℝ}, 0 < ε → ε < η → 0 < δ → δ < η →
      IsRegularizedPointSource q ε y u → IsRegularizedPointSource q δ y v →
        ∀ x, |u (s, x) - v (s, x)| < e := by
  let K := heatKernel (s - s / 2) 0
  have hK : 0 < K := heatKernel_pos (by linarith) _
  obtain ⟨η, hη, h⟩ := regularizedPointSource_l1_cauchy hq y (s := s / 2) (by positivity)
    (show 0 < e / K by positivity)
  refine ⟨η, hη, ?_⟩
  intro ε δ u v hε hεη hδ hδη hu hv x
  have hL := h hε hεη hδ hδη hu hv
  have hpoint := (hu.compare_after hv hq hε hδ (a := s / 2) (s := s) (by positivity)
    (by linarith)).2 x
  exact hpoint.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hK).mp hL)

/-- A jointly measurable point-source limit with free Gaussian domination,
approximated uniformly in space at each positive time by every sufficiently
fine Gaussian regularization. -/
def IsPointSourceLimit (q y : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  Measurable u ∧ (∀ s > 0, ∀ x, 0 ≤ u (s, x) ∧ u (s, x) ≤ q * heatKernel s (x - y)) ∧
    ∀ s > 0, ∀ e > 0, ∃ η > (0 : ℝ), ∀ {ε : ℝ} {v : ℝ × ℝ → ℝ},
      0 < ε → ε < η → IsRegularizedPointSource q ε y v →
        ∀ x, |v (s, x) - u (s, x)| < e

/-- Construction of the point-source limit by the spatial uniform Cauchy
estimate. The estimates identify the same limit for arbitrary regularizing
variances, independently of the sequence used to construct it. -/
theorem exists_isPointSourceLimit {q : ℝ} (hq : 0 ≤ q) (y : ℝ) :
    ∃ u, IsPointSourceLimit q y u := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose W hW using fun n : ℕ => exists_isRegularizedPointSource hq (hr n) y
  let V (n : ℕ) : ℝ × ℝ → ℝ := {p | (0 : ℝ) < p.1}.indicator (W n)
  have hVm (n : ℕ) : Measurable (V n) :=
    (hW n).1.indicator (measurableSet_lt measurable_const measurable_fst)
  have hV (n : ℕ) (p : ℝ × ℝ) (hp : 0 < p.1) : V n p = W n p  :=
    indicator_of_mem (show p ∈ {p : ℝ × ℝ | (0 : ℝ) < p.1} from hp) _
  have hlim (p : ℝ × ℝ) : ∃ w : ℝ, Tendsto (fun n => V n p) atTop (𝓝 w) := by
    by_cases hp : 0 < p.1
    · apply cauchySeq_tendsto_of_complete
      refine Metric.cauchySeq_iff.mpr (fun e he => ?_)
      obtain ⟨η, hη, h⟩ := regularizedPointSource_uniform_cauchy hq y hp he
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hr₀.eventually (eventually_lt_nhds hη))
      refine ⟨N, fun n hn m hm => ?_⟩
      rw [Real.dist_eq, hV n p hp, hV m p hp]
      exact h (hr n) (hN n hn) (hr m) (hN m hm) (hW n) (hW m) p.2
    · refine ⟨0, ?_⟩
      have heq : (fun n => V n p) = fun _ => 0 :=
        funext fun n => indicator_of_notMem (show p ∉ {p : ℝ × ℝ | (0 : ℝ) < p.1} from hp) _
      rw [heq]
      exact tendsto_const_nhds
  choose u hu using hlim
  have hU (s : ℝ) (hs : 0 < s) (x : ℝ) :
      Tendsto (fun n => W n (s, x)) atTop (𝓝 (u (s, x))) := by
    have hVeq : (fun n => V n (s, x)) = fun n => W n (s, x) :=
      funext fun n => hV n (s, x) hs
    rw [← hVeq]
    exact hu (s, x)
  refine ⟨u, measurable_of_tendsto_metrizable hVm (tendsto_pi_nhds.mpr hu), ?_, ?_⟩
  · intro s hs x
    have harg : Tendsto (fun n => s + r n) atTop (𝓝 s) := by
      simpa only [add_zero] using tendsto_const_nhds.add hr₀ (a := s)
    have hker := ((continuousAt_heatKernel_variance hs (x - y)).tendsto.comp harg).const_mul q
    exact ⟨ge_of_tendsto' (hU s hs x) (fun n => ((hW n).2 s hs.le x).1),
      le_of_tendsto_of_tendsto' (hU s hs x) hker (fun n => ((hW n).2 s hs.le x).2.1)⟩
  · intro s hs e he
    obtain ⟨η, hη, h⟩ := regularizedPointSource_uniform_cauchy hq y hs (half_pos he)
    refine ⟨η, hη, ?_⟩
    intro ε v hε hεη hv x
    have hlim' : Tendsto (fun n => |v (s, x) - W n (s, x)|) atTop
        (𝓝 |v (s, x) - u (s, x)|) := (tendsto_const_nhds.sub (hU s hs x)).abs
    have hb : |v (s, x) - u (s, x)| ≤ e / 2 := by
      apply le_of_tendsto hlim'
      exact (hr₀.eventually (eventually_lt_nhds hη)).mono (fun n hn =>
        (h hε hεη (hr n) hn hv (hW n) x).le)
    exact hb.trans_lt (by linarith)

theorem IsPointSourceLimit.integrable_slice {q y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q y u) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => u (s, x)) :=
  (integral_regularizedPointSource_le (hu.1.comp (measurable_const.prodMk measurable_id))
    hs y (fun x => (hu.2.1 s hs x).1) (fun x => (hu.2.1 s hs x).2)).1

/-- Every sequence of positive Gaussian regularization parameters tending
to zero converges pointwise to the constructed limit at positive times. -/
theorem IsPointSourceLimit.tendsto_of_sequence {q y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q y u) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0)) {V : ℕ → ℝ × ℝ → ℝ}
    (hV : ∀ n, IsRegularizedPointSource q (r n) y (V n)) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Tendsto (fun n => V n (s, x)) atTop (𝓝 (u (s, x))) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨η, hη, h⟩ := hu.2.2 s hs e he
  exact (hr₀.eventually (eventually_lt_nhds hη)).mono fun n hn => by
    simpa only [Real.dist_eq] using h (hr n) hn (hV n) x

/-- The Gaussian regularizations converge to the limit in (L^1) along
every sequence of positive parameters tending to zero. -/
theorem IsPointSourceLimit.tendsto_l1_of_sequence {q y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q y u) (hq : 0 ≤ q) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0)) {V : ℕ → ℝ × ℝ → ℝ}
    (hV : ∀ n, IsRegularizedPointSource q (r n) y (V n)) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => ∫ x, |V n (s, x) - u (s, x)|) atTop (𝓝 0) := by
  let C := Real.sqrt (2 * Real.pi * (s + 1)) / Real.sqrt (2 * Real.pi * s)
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop) (F := fun n x => |V n (s, x) - u (s, x)|)
    (f := fun _ : ℝ => 0)
    (fun x => (q * C) * heatKernel (s + 1) (x - y) + q * heatKernel s (x - y))
  simp only [integral_zero] at h
  apply h
  · have harg : Measurable (fun x : ℝ => (s, x)) := measurable_const.prodMk measurable_id
    exact Eventually.of_forall fun n =>
      ((((hV n).1.comp harg).sub (hu.1.comp harg)).abs).aestronglyMeasurable
  · filter_upwards [hr₀.eventually (eventually_lt_nhds zero_lt_one)] with n hn
    exact ae_of_all _ (fun x => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      calc
        _ ≤ V n (s, x) + u (s, x) := by
          simpa only [abs_of_nonneg ((hV n).2 s hs.le x).1,
            abs_of_nonneg (hu.2.1 s hs x).1] using abs_sub (V n (s, x)) (u (s, x))
        _ ≤ q * heatKernel (s + r n) (x - y) + q * heatKernel s (x - y) :=
          add_le_add ((hV n).2 s hs.le x).2.1 (hu.2.1 s hs x).2
        _ ≤ _ := by
          rw [mul_assoc]
          exact add_le_add_right (mul_le_mul_of_nonneg_left
            (heatKernel_le_of_variance_mem hs (by linarith [hr n]) (by linarith) _) hq) _)
  · exact (integrable_gauss_shift_mul (by positivity) (q * C) y).add
      (integrable_gauss_shift_mul hs q y)
  · exact ae_of_all _ fun x => by
      have hn := ((hu.tendsto_of_sequence hr hr₀ hV hs x).sub_const (u (s, x))).abs
      simpa only [sub_self, abs_zero] using hn

end SBM
