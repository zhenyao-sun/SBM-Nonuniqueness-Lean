import SBM.PointSourceMild

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

private theorem integrable_pointGaussian {s : ℝ} (hs : 0 < s) (q y : ℝ) :
    Integrable (fun x => q * heatKernel s (x - y)) := by
  simpa only [show ∀ x : ℝ, x - y = -(y - x) by intro x; ring, heatKernel_neg] using
    (integrable_heatKernel_sub hs y).const_mul q

private theorem integral_abs_sub_triangle {f g h : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ x, |f x - h x|) ≤ (∫ x, |f x - g x|) + ∫ x, |g x - h x| := by
  have hi : Integrable (fun x => |f x - g x|) := (hf.sub hg).abs
  have hj : Integrable (fun x => |g x - h x|) := (hg.sub hh).abs
  rw [← integral_add hi hj]
  exact integral_mono (hf.sub hh).abs (hi.add hj)
    (fun x => by simpa only [sub_add_sub_cancel] using abs_add_le (f x - g x) (g x - h x))

/-- The early-time (L^1) error estimate persists at the point-source limit. -/
theorem IsPointSourceLimit.l1_free_error {q y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q y u) (hq : 0 ≤ q) {s : ℝ} (hs : 0 < s) :
    (∫ x, |u (s, x) - q * heatKernel s (x - y)|) ≤
      q ^ 2 * pointSourceL1Constant * Real.sqrt s := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose V hV using fun n : ℕ => exists_isRegularizedPointSource hq (hr n) y
  let f : ℝ → ℝ := fun x => q * heatKernel s (x - y)
  let f' (n : ℕ) : ℝ → ℝ := fun x => q * heatKernel (s + r n) (x - y)
  let C := q ^ 2 * pointSourceL1Constant * Real.sqrt s
  have hf : Integrable f := integrable_pointGaussian hs q y
  have hf' (n : ℕ) : Integrable (f' n) := integrable_pointGaussian (by positivity) q y
  have harg : Tendsto (fun n => s + r n) atTop (𝓝 s) := by
    simpa only [add_zero] using tendsto_const_nhds.add hr₀ (a := s)
  have hfree : Tendsto (fun n => ∫ x, |f' n x - f x|) atTop (𝓝 0) := by
    have he (t x : ℝ) : heatKernel t (x - y) = heatKernel t (y - x) := by
      rw [show x - y = -(y - x) by ring, heatKernel_neg]
    simp_rw [f', f, he, ← mul_sub, abs_mul, abs_of_nonneg hq, integral_const_mul]
    simpa only [mul_zero] using
      ((tendsto_integral_abs_sub_heatKernel_variance hs y).comp harg).const_mul q
  have hclose := hu.tendsto_l1_of_sequence hq hr hr₀ hV hs
  have hconv : Tendsto (fun n =>
      (∫ x, |V n (s, x) - u (s, x)|) + C + ∫ x, |f' n x - f x|) atTop (𝓝 C) := by
    simpa only [zero_add, add_zero] using (hclose.add_const C).add hfree
  apply ge_of_tendsto' hconv
  intro n
  have hVi := (hV n).integrable_slice (hr n) hs.le
  calc
    _ ≤ (∫ x, |V n (s, x) - u (s, x)|) + ∫ x, |V n (s, x) - f x| := by
      simpa only [abs_sub_comm (u (_, _))] using integral_abs_sub_triangle (hu.integrable_slice hs) hVi hf
    _ ≤ (∫ x, |V n (s, x) - u (s, x)|) + (C + ∫ x, |f' n x - f x|) :=
      add_le_add_left ((integral_abs_sub_triangle hVi (hf' n) hf).trans
        (add_le_add_right ((hV n).l1_free_error (hr n) hs.le) _)) _
    _ = _ := by ring

/-- The point-source absorption flow starts with the full mass of the
point datum. -/
theorem IsPointSourceLimit.tendsto_initial_mass {q y : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPointSourceLimit q y u) (hq : 0 ≤ q) :
    Tendsto (fun s => ∫ x, u (s, x)) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
  have hbound (s : ℝ) (hs : 0 < s) :
      |(∫ x, u (s, x)) - q| ≤ q ^ 2 * pointSourceL1Constant * Real.sqrt s := by
    have hf := integrable_pointGaussian hs q y
    have hEq : (∫ x, q * heatKernel s (x - y)) = q := by
      have he (x : ℝ) : heatKernel s (x - y) = heatKernel s (y - x) := by
        rw [show x - y = -(y - x) by ring, heatKernel_neg]
      simp_rw [he, integral_const_mul, integral_heatKernel_sub hs y, mul_one]
    calc
      _ = |∫ x, u (s, x) - q * heatKernel s (x - y)| := by
        rw [integral_sub (hu.integrable_slice hs) hf, hEq]
      _ ≤ _ := abs_integral_le_integral_abs.trans (hu.l1_free_error hq hs)
  apply Metric.tendsto_nhds.mpr
  intro e he
  have h : ∀ᶠ s : ℝ in 𝓝 0, q ^ 2 * pointSourceL1Constant * Real.sqrt s < e := by
    have hc : Continuous (fun s : ℝ => q ^ 2 * pointSourceL1Constant * Real.sqrt s) := by fun_prop
    exact hc.continuousAt.eventually (eventually_lt_nhds (by simpa using he))
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with s hs hv
  simpa only [Real.dist_eq] using (hbound s hs).trans_lt hv

end SBM
