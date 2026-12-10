import SBM.SelectionSignedProductTaylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter Finset MeasureTheory Set
open scoped Topology

namespace SBM.SelectionIntegratingFactorMesh

open SBM.SelectionSignedProductTaylor

/-- In the scalar gap equation, the log factor has increment
`m + ell - a/2`. The noise bracket is `a`, the cross bracket is `c`,
and `f` is the off-diagonal and source drift increment. The second
order signed-product estimate separates these terms from the error of
freezing the gap at the left endpoint in the finite-variation terms. -/
theorem abs_reciprocal_product_step_le
    {x y u v m n a c ell b f K δ : ℝ}
    (hu : u = m + ell - a / 2) (hv : v = n + b)
    (hx : |x| ≤ K) (hy : |y| ≤ K) (hy' : |y + v| ≤ K)
    (hdu : |u| ≤ δ) (hdv : |v| ≤ δ) (hdm : |m| ≤ δ) :
    |Real.exp (-(x + u)) * (y + v) - Real.exp (-x) * y -
        Real.exp (-x) * f - innovation x y m n a c| ≤
      Real.exp K * δ *
        ((K * Real.exp δ + 1) * u ^ 2 + (K + 1) * |2 * ell - a| + |b|) +
        Real.exp K * |b - y * ell + y * a - c - f| := by
  have hu' : u = m + (2 * ell - a) / 2 := by linarith
  have h := abs_product_increment_sub_innovation_le hu' hv hx hy hy' hdu hdv hdm
  have halg :
      innovation x y m n (2 * ell - a) b - Real.exp (-x) * f -
        innovation x y m n a c =
      Real.exp (-x) * (b - y * ell + y * a - c - f) := by
    unfold innovation
    ring
  have heq :
      Real.exp (-(x + u)) * (y + v) - Real.exp (-x) * y -
          Real.exp (-x) * f - innovation x y m n a c =
        (Real.exp (-(x + u)) * (y + v) - Real.exp (-x) * y -
          innovation x y m n (2 * ell - a) b) +
          Real.exp (-x) * (b - y * ell + y * a - c - f) := by
    linarith only [halg]
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add h ?_)
  rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((neg_le_abs x).trans hx))
    (abs_nonneg _)

/-- For actual time primitives the freezing error in the reciprocal-product
step is controlled by gap oscillation times the sum of drift and bracket
variations. The external and off-diagonal source cancels exactly. -/
theorem abs_drift_freezing_error_le
    {d ell α q : ℝ → ℝ} {s t δ : ℝ}
    (hell : IntegrableOn ell (Ioc s t)) (hα : IntegrableOn α (Ioc s t))
    (hq : IntegrableOn q (Ioc s t))
    (helld : IntegrableOn (fun r => ell r * d r) (Ioc s t))
    (hαd : IntegrableOn (fun r => α r * d r) (Ioc s t))
    (hosc : ∀ r ∈ Ioc s t, |d r - d s| ≤ δ) :
    |(∫ r in Ioc s t, ell r * d r + q r) -
        d s * (∫ r in Ioc s t, ell r) + d s * (∫ r in Ioc s t, α r) -
        (∫ r in Ioc s t, α r * d r) - (∫ r in Ioc s t, q r)| ≤
      δ * ((∫ r in Ioc s t, |ell r|) + ∫ r in Ioc s t, |α r|) := by
  let g (r : ℝ) := (ell r * d r - d s * ell r) + (d s * α r - α r * d r)
  have hg : IntegrableOn g (Ioc s t) :=
    (helld.sub (hell.const_mul _)).add ((hα.const_mul _).sub hαd)
  have heq :
      (∫ r in Ioc s t, ell r * d r + q r) -
          d s * (∫ r in Ioc s t, ell r) + d s * (∫ r in Ioc s t, α r) -
          (∫ r in Ioc s t, α r * d r) - (∫ r in Ioc s t, q r) =
        ∫ r in Ioc s t, g r := by
    have he := integral_add (helld.sub (hell.const_mul (d s)))
      ((hα.const_mul (d s)).sub hαd)
    simp only [Pi.sub_apply] at he
    change (∫ r in Ioc s t, g r) = _ at he
    rw [he, integral_add helld hq, integral_sub helld (hell.const_mul _),
      integral_sub (hα.const_mul _) hαd, integral_const_mul, integral_const_mul]
    ring
  rw [heq]
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono_ae hg.abs ((hell.abs.add hα.abs).const_mul δ) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have he : g r = (ell r - α r) * (d r - d s) := by dsimp [g]; ring
    change |g r| ≤ δ * (|ell r| + |α r|)
    rw [he, abs_mul, mul_comm δ]
    exact mul_le_mul (abs_sub _ _) (hosc r hr) (abs_nonneg _)
      (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  simpa only [integral_const_mul, integral_add' hell.abs hα.abs] using h

/-- A cell quadrature error for the forcing is bounded by oscillation of
the reciprocal factor times the absolute source variation. -/
theorem abs_forcing_quadrature_error_le
    {w q : ℝ → ℝ} {s t δ : ℝ}
    (hq : IntegrableOn q (Ioc s t))
    (hwq : IntegrableOn (fun r => w r * q r) (Ioc s t))
    (hosc : ∀ r ∈ Ioc s t, |w s - w r| ≤ δ) :
    |w s * (∫ r in Ioc s t, q r) - ∫ r in Ioc s t, w r * q r| ≤
      δ * ∫ r in Ioc s t, |q r| := by
  rw [← integral_const_mul, ← integral_sub (hq.const_mul _) hwq]
  refine abs_integral_le_integral_abs.trans ?_
  have hi := (hq.const_mul (w s)).sub hwq
  have h := integral_mono_ae hi.abs (hq.abs.const_mul δ) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change |w s * q r - w r * q r| ≤ δ * |q r|
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hosc r hr) (abs_nonneg _))
  simpa only [integral_const_mul] using h

/-- Pathwise partition limit for the reciprocal integrating factor. The
centered innovation is exactly the one in the existing signed-product
Taylor lemma, with the original (positive) quadratic-variation increment.
The three limits are the centered noise sum, the weighted forcing sum,
and the nonnegative mesh error bound. -/
theorem endpoint_of_reciprocal_partitions
    {x₀ x₁ y₀ y₁ I K : ℝ}
    (len : ℕ → ℕ) (x y m n a c ell b f δ : ℕ → ℕ → ℝ)
    (hends : ∀ j, x j 0 = x₀ ∧ x j (len j) = x₁ ∧
      y j 0 = y₀ ∧ y j (len j) = y₁)
    (hx : ∀ j i, i ≤ len j → |x j i| ≤ K)
    (hy : ∀ j i, i ≤ len j → |y j i| ≤ K)
    (hstep : ∀ j i, i < len j →
      x j (i + 1) - x j i = m j i + ell j i - a j i / 2 ∧
      y j (i + 1) - y j i = n j i + b j i)
    (hosc : ∀ j i, i < len j →
      |x j (i + 1) - x j i| ≤ δ j i ∧
      |y j (i + 1) - y j i| ≤ δ j i ∧ |m j i| ≤ δ j i)
    (hnoise : Tendsto (fun j => ∑ i ∈ range (len j),
      innovation (x j i) (y j i) (m j i) (n j i) (a j i) (c j i)) atTop (𝓝 0))
    (hforce : Tendsto (fun j => ∑ i ∈ range (len j),
      Real.exp (-x j i) * f j i) atTop (𝓝 I))
    (herr : Tendsto (fun j => ∑ i ∈ range (len j),
      (Real.exp K * δ j i * ((K * Real.exp (δ j i) + 1) * (x j (i + 1) - x j i) ^ 2 +
        (K + 1) * |2 * ell j i - a j i| + |b j i|) +
      Real.exp K * |b j i - y j i * ell j i + y j i * a j i - c j i - f j i|)) atTop (𝓝 0)) :
    Real.exp (-x₁) * y₁ = Real.exp (-x₀) * y₀ + I := by
  let F (j i : ℕ) := Real.exp (-x j i) * y j i
  have hbound (j : ℕ) :
      |Real.exp (-x₁) * y₁ - Real.exp (-x₀) * y₀ -
        (∑ i ∈ range (len j), Real.exp (-x j i) * f j i) -
        (∑ i ∈ range (len j), innovation (x j i) (y j i) (m j i) (n j i) (a j i) (c j i))| ≤
      ∑ i ∈ range (len j),
        (Real.exp K * δ j i * ((K * Real.exp (δ j i) + 1) * (x j (i + 1) - x j i) ^ 2 +
          (K + 1) * |2 * ell j i - a j i| + |b j i|) +
        Real.exp K * |b j i - y j i * ell j i + y j i * a j i - c j i - f j i|) := by
    have ht : F j (len j) - F j 0 = Real.exp (-x₁) * y₁ - Real.exp (-x₀) * y₀ := by
      simp only [F, (hends j).1, (hends j).2.1, (hends j).2.2.1, (hends j).2.2.2]
    rw [← ht, ← sum_range_sub (F j), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    have hil := mem_range.mp hi
    have hx' : x j i + (x j (i + 1) - x j i) = x j (i + 1) := by ring
    have hy' : y j i + (y j (i + 1) - y j i) = y j (i + 1) := by ring
    have hb : |y j i + (y j (i + 1) - y j i)| ≤ K := by
      rw [hy']; exact hy j (i + 1) hil
    have h := abs_reciprocal_product_step_le (hstep j i hil).1 (hstep j i hil).2
      (hx j i hil.le) (hy j i hil.le) hb (hosc j i hil).1 (hosc j i hil).2.1
      (hosc j i hil).2.2 (c := c j i) (f := f j i)
    simpa only [hx', hy', F] using h
  have hconst : Tendsto (fun _ : ℕ => Real.exp (-x₁) * y₁ - Real.exp (-x₀) * y₀)
      atTop (𝓝 (Real.exp (-x₁) * y₁ - Real.exp (-x₀) * y₀)) := tendsto_const_nhds
  have hlim := ((hconst.sub hforce).sub hnoise).abs
  have h₀ := le_of_tendsto_of_tendsto' hlim herr hbound
  simp only [sub_zero] at h₀
  have he := abs_eq_zero.mp (le_antisymm h₀ (abs_nonneg _))
  linarith

/-- Recover the original lattice gap from the reciprocal product and its
weighted forcing. The factor is positive even for a sign-changing gap. -/
theorem variation_of_constants_of_reciprocal {x d v : ℝ} {s t : ℝ} {X q : ℝ → ℝ}
    (h : Real.exp (-x) * d = v + ∫ r in Ioc s t, Real.exp (-X r) * q r) :
    d = Real.exp x * (v + ∫ r in Ioc s t, q r / Real.exp (X r)) := by
  simp_rw [Real.exp_neg, div_eq_mul_inv, mul_comm (q _)] at *
  calc
    d = Real.exp x * ((Real.exp x)⁻¹ * d) := by rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    _ = _ := congrArg (fun z => Real.exp x * z) h

end SBM.SelectionIntegratingFactorMesh
