import SBM.QuadraticAbsorptionGlobal

open MeasureTheory Set

namespace SBM

/-- Free heat propagation of a shifted Gaussian adds the two variances. -/
theorem heatFlow_heatKernel_translate {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (x y : ℝ) :
    heatFlow (fun z => heatKernel ε (z - y)) t x = heatKernel (t + ε) (x - y) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [heatFlow]
  rw [heatFlow, if_pos ht]
  exact integral_heatKernel_mul_heatKernel ht hε x y

/-- Gaussian mollifications of a point mass have global absorption
solutions bounded pointwise by the Gaussian with the summed variance. -/
theorem exists_regularizedPointSource_absorption {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε)
    (a y : ℝ) :
    let f : ℝ → ℝ := fun z => q * heatKernel ε (z - y)
    ∃ u : ℝ × ℝ → ℝ, Measurable u ∧ ∀ s ≥ a, ∀ x,
      0 ≤ u (s, x) ∧ u (s, x) ≤ q * heatKernel (s - a + ε) (x - y) ∧
        u (s, x) = quadraticAbsorptionMap f u a s x := by
  let f : ℝ → ℝ := fun z => q * heatKernel ε (z - y)
  have hf : Measurable f := ((continuous_heatKernel hε).comp
    (show Continuous (fun z : ℝ => z - y) by fun_prop)).measurable.const_mul q
  have hB (x : ℝ) : f x ∈ Icc 0 (q * heatKernel ε 0) :=
    ⟨mul_nonneg hq (heatKernel_nonneg _ _),
      mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hε (x - y)) hq⟩
  obtain ⟨u, hu, hU⟩ := exists_quadraticAbsorption_nonneg_global hf (a := a) hB
  refine ⟨u, hu, fun s hs x => ?_⟩
  obtain ⟨hb, he⟩ := hU (s, x) ⟨hs, mem_univ _⟩
  refine ⟨hb.1, ?_, he⟩
  calc
    _ ≤ heatFlow f (s - a) x := he.le.trans (quadraticAbsorptionMap_le_heatFlow f u a s x)
    _ = _ := by
      dsimp [f]
      rw [heatFlow_const_mul, heatFlow_heatKernel_translate hε (sub_nonneg.mpr hs)]

/-- Any nonnegative field dominated by the regularized free point-source
bound has mass at most the original point mass. -/
theorem integral_regularizedPointSource_le {u : ℝ → ℝ} (hu : Measurable u)
    {q r : ℝ} (hr : 0 < r) (y : ℝ) (h₀ : ∀ x, 0 ≤ u x)
    (hB : ∀ x, u x ≤ q * heatKernel r (x - y)) :
    Integrable u ∧ (∫ x, u x) ≤ q := by
  have heq (x : ℝ) : heatKernel r (x - y) = heatKernel r (y - x) := by
    rw [show x - y = -(y - x) by ring, heatKernel_neg]
  have hi : Integrable (fun x => q * heatKernel r (x - y)) := by
    simpa only [heq] using (integrable_heatKernel_sub hr y).const_mul q
  have hui : Integrable u := hi.mono' hu.aestronglyMeasurable (ae_of_all _ fun x => by
    simpa only [Real.norm_of_nonneg (h₀ x)] using hB x)
  refine ⟨hui, (integral_mono hui hi hB).trans_eq ?_⟩
  simp_rw [heq, integral_const_mul, integral_heatKernel_sub hr y, mul_one]

/-- The dimensionless residual of the Gaussian barrier is nonnegative
with a constant depending only on its shape exponent. -/
theorem exists_pointSourceGaussianBarrier_constant {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∀ r : ℝ, 0 ≤ r →
      -1 + d + (d - 2 * d ^ 2) * r + C / 2 * Real.exp (-d * r) ≥ 0 := by
  let k := d - 2 * d ^ 2
  have hk : 0 < k := by
    have h := mul_pos hd₀ (show 0 < 1 - 2 * d by linarith)
    dsimp [k]
    nlinarith
  let R := (1 - d) / k
  let C := 2 * (1 - d) * Real.exp (d * R)
  have hd : 0 < 1 - d := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun r hr => ?_⟩
  change 0 ≤ -1 + d + k * r + C / 2 * Real.exp (-d * r)
  by_cases hR : R ≤ r
  · have h := (div_le_iff₀ hk).mp hR
    exact add_nonneg (by linarith) (by positivity)
  · have he : Real.exp (-d * R) ≤ Real.exp (-d * r) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge hR) (neg_nonpos.mpr hd₀.le))
    have hmul : C / 2 * Real.exp (-d * R) = 1 - d := by
      have hE : Real.exp (d * R) * Real.exp (-d * R) = 1 := by
        rw [← Real.exp_add, show d * R + -d * R = 0 by ring, Real.exp_zero]
      calc
        _ = (1 - d) * (Real.exp (d * R) * Real.exp (-d * R)) := by dsimp [C]; ring
        _ = _ := by rw [hE, mul_one]
    have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ C / 2 by positivity)
    rw [hmul] at hh
    linarith [mul_nonneg hk.le hr]

/-- The Gaussian barrier used for the point-source absorption estimate. -/
noncomputable def pointSourceGaussianBarrier (C d s x : ℝ) : ℝ :=
  (C / s) * Real.exp (-d * x ^ 2 / s)

private theorem hasDerivAt_const_over {s : ℝ} (hs : s ≠ 0) (C : ℝ) :
    HasDerivAt (fun v : ℝ => C / v) (-C / s ^ 2) s := by
  simpa [id] using (hasDerivAt_const s C).div (hasDerivAt_id s) hs

/-- Time derivative of the regular Gaussian barrier on the positive half-line. -/
theorem hasDerivAt_pointSourceGaussianBarrier_time (C d : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun r => pointSourceGaussianBarrier C d r x)
      (pointSourceGaussianBarrier C d s x / s * (-1 + d * x ^ 2 / s)) s := by
  have h := (hasDerivAt_const_over hs.ne' C).mul
    (hasDerivAt_const_over hs.ne' (-d * x ^ 2)).exp
  refine h.congr_deriv ?_
  dsimp only [pointSourceGaussianBarrier]
  field_simp [hs.ne']

private theorem hasDerivAt_pointSourceGaussianBarrier_space (C d s x : ℝ) :
    HasDerivAt (pointSourceGaussianBarrier C d s)
      ((-2 * d / s * x) * pointSourceGaussianBarrier C d s x) x := by
  have hs : HasDerivAt (fun y : ℝ => -d * y ^ 2 / s) ((-d * (2 * x)) / s) x := by
    simpa [id] using (((hasDerivAt_id x).pow 2).const_mul (-d)).div_const s
  refine (hs.exp.const_mul (C / s)).congr_deriv ?_
  dsimp only [pointSourceGaussianBarrier]
  ring

/-- Second spatial derivative of the Gaussian barrier. -/
theorem deriv_deriv_pointSourceGaussianBarrier_space (C d : ℝ)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    deriv (deriv (pointSourceGaussianBarrier C d s)) x =
      pointSourceGaussianBarrier C d s x / s * (-2 * d + 4 * d ^ 2 * (x ^ 2 / s)) := by
  have hEq : deriv (pointSourceGaussianBarrier C d s) =
      fun y => (-2 * d / s * y) * pointSourceGaussianBarrier C d s y :=
    funext fun y => (hasDerivAt_pointSourceGaussianBarrier_space C d s y).deriv
  rw [hEq]
  have hlin : HasDerivAt (fun y : ℝ => -2 * d / s * y) (-2 * d / s) x := by
    simpa [id] using (hasDerivAt_id x).const_mul (-2 * d / s)
  have hd := (hlin.mul (hasDerivAt_pointSourceGaussianBarrier_space C d s x)).deriv
  change deriv (fun y => (-2 * d / s * y) * pointSourceGaussianBarrier C d s y) x = _ at hd
  rw [hd]
  field_simp [hs.ne']
  ring

/-- The Gaussian barrier is a classical supersolution of the quadratic
absorption equation at every positive time. -/
theorem exists_pointSourceGaussianBarrier_supersolution {d : ℝ}
    (hd₀ : 0 < d) (hd₁ : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∀ {s : ℝ}, 0 < s → ∀ x,
      0 ≤ deriv (fun r => pointSourceGaussianBarrier C d r x) s -
        (1 / 2 : ℝ) * deriv (deriv (pointSourceGaussianBarrier C d s)) x +
        (1 / 2 : ℝ) * pointSourceGaussianBarrier C d s x ^ 2 := by
  obtain ⟨C, hC, hB⟩ := exists_pointSourceGaussianBarrier_constant hd₀ hd₁
  refine ⟨C, hC, fun {s} hs x => ?_⟩
  rw [(hasDerivAt_pointSourceGaussianBarrier_time C d hs x).deriv,
    deriv_deriv_pointSourceGaussianBarrier_space C d hs x]
  let r := x ^ 2 / s
  let u := pointSourceGaussianBarrier C d s x
  have hu : 0 ≤ u / s := by dsimp [u, pointSourceGaussianBarrier]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hform : u = C / s * Real.exp (-d * r) := by
    dsimp [u, r, pointSourceGaussianBarrier]
    congr 2
    ring
  calc
    0 ≤ u / s * (-1 + d + (d - 2 * d ^ 2) * r + C / 2 * Real.exp (-d * r)) :=
      mul_nonneg hu (hB r hr)
    _ = _ := by
      change _ = u / s * (-1 + d * x ^ 2 / s) -
        (1 / 2 : ℝ) * (u / s * (-2 * d + 4 * d ^ 2 * r)) + (1 / 2 : ℝ) * u ^ 2
      rw [hform]
      dsimp [r]
      ring

/-- For a fixed point mass, the Gaussian barrier dominates the free
point-source profile at all sufficiently small positive times. -/
theorem pointSourceHeatKernel_le_gaussianBarrier {q C d s : ℝ}
    (hq : 0 ≤ q) (hs : 0 < s) (hd : d ≤ 1 / 2)
    (hscale : q * Real.sqrt s ≤ C * Real.sqrt (2 * Real.pi)) (x : ℝ) :
    q * heatKernel s x ≤ pointSourceGaussianBarrier C d s x := by
  have hb : 0 < Real.sqrt (2 * Real.pi * s) := Real.sqrt_pos.mpr (by positivity)
  have hroot : Real.sqrt (2 * Real.pi * s) =
      Real.sqrt (2 * Real.pi) * Real.sqrt s := Real.sqrt_mul (by positivity) _
  have hcoef : q / Real.sqrt (2 * Real.pi * s) ≤ C / s := by
    refine (div_le_div_iff₀ hb hs).mpr ?_
    calc
      _ = (q * Real.sqrt s) * Real.sqrt s := by
        rw [mul_assoc, ← pow_two, Real.sq_sqrt hs.le]
      _ ≤ (C * Real.sqrt (2 * Real.pi)) * Real.sqrt s :=
        mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg _)
      _ = _ := by rw [hroot, mul_assoc]
  have hexp : -(x ^ 2) / (2 * s) ≤ -d * x ^ 2 / s := by
    rw [show -(x ^ 2) / (2 * s) = (-(x ^ 2) / 2) / s by ring]
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg x)]
  rw [heatKernel, if_pos hs, pointSourceGaussianBarrier, ← mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul hcoef (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le
    ((div_nonneg hq hb.le).trans hcoef)

end SBM
