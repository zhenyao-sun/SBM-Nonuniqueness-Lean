import SBM.AbsorptionTestSpatialRegularity

open MeasureTheory Set

namespace SBM.SelectionSignedScreenCutoff

open SBM

/-- The two cutoff correction terms are unchanged for signed tests.
The time identity holds within any closed slab, including its endpoints. -/
theorem signed_screen_cutoff_time_derivative
    {w source : ℝ × ℝ → ℝ} {χ : ℝ → ℝ} {b T : ℝ}
    (hχ : ContDiff ℝ 2 χ) (hSpace : AbsorptionTestSpatialC2 w b T)
    {r : ℝ} (hr : r ∈ Icc b T) (x : ℝ)
    (hTime : HasDerivWithinAt (fun s => w (s,x))
      (source (r,x)-absorptionSpaceDeriv (absorptionSpaceDeriv w) (r,x)/2) (Icc b T) r) :
    HasDerivWithinAt (fun s => χ x*w (s,x))
      (χ x*source (r,x) + deriv χ x*absorptionSpaceDeriv w (r,x) +
        deriv (deriv χ) x*w (r,x)/2 -
        absorptionSpaceDeriv (absorptionSpaceDeriv (fun p => χ p.2*w p)) (r,x)/2)
      (Icc b T) r := by
  let u (y : ℝ) := w (r,y)
  have hu : ContDiff ℝ 2 u := hSpace.slices r hr
  have hχ' : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp hχ).2.2
  have hu' : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu).2.2
  have hDχ (y : ℝ) := (hχ.differentiable (by norm_num) y).hasDerivAt
  have hDu (y : ℝ) := (hu.differentiable (by norm_num) y).hasDerivAt
  have hfirst : deriv (fun y => χ y*u y) =
      fun y => deriv χ y*u y+χ y*deriv u y := funext fun y => ((hDχ y).mul (hDu y)).deriv
  have hsecond : deriv (deriv (fun y => χ y*u y)) x =
      deriv (deriv χ) x*u x+deriv χ x*deriv u x+
        (deriv χ x*deriv u x+χ x*deriv (deriv u) x) := by
    rw [hfirst]
    exact ((((hχ'.differentiable (by norm_num) x).hasDerivAt).mul (hDu x)).add
      ((hDχ x).mul ((hu'.differentiable (by norm_num) x).hasDerivAt))).deriv
  convert hTime.const_mul (χ x) using 1
  change χ x*source (r,x) + deriv χ x*deriv u x + deriv (deriv χ) x*u x/2 -
    deriv (deriv (fun y => χ y*u y)) x/2 =
    χ x*(source (r,x)-deriv (deriv u) x/2)
  rw [hsecond]
  ring

/-- Uniform cutoff error for a signed field, with explicit weights for
the cutoff's first and second derivative bounds. -/
theorem signed_screen_cutoff_error_bound
    {w : ℝ × ℝ → ℝ} {χ : ℝ → ℝ} {b T M D Dχ Eχ : ℝ}
    (hχ : ContDiff ℝ 2 χ) (hDχ : ∀ y, |deriv χ y| ≤ Dχ)
    (hEχ : ∀ y, |deriv (deriv χ) y| ≤ Eχ)
    (hM : ∀ r ∈ Icc b T, ∀ y, |w (r,y)| ≤ M)
    (hD : ∀ r ∈ Icc b T, ∀ y, |absorptionSpaceDeriv w (r,y)| ≤ D)
    {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : r ∈ Icc b T) (x : ℝ) :
    |deriv (fun y => χ (y/R)) x*absorptionSpaceDeriv w (r,x) +
      deriv (deriv (fun y => χ (y/R))) x*w (r,x)/2| ≤ Dχ*D/R+Eχ*M/(2*R^2) := by
  let f (y : ℝ) := χ (y/R)
  have hχ' : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp hχ).2.2
  have hf' (y : ℝ) : deriv f y = deriv χ (y/R)/R := by
    have h := ((hχ.differentiable (by norm_num) (y/R)).hasDerivAt).comp y
      ((hasDerivAt_id y).div_const R)
    simpa only [f,Function.comp_apply,div_eq_mul_inv,one_mul] using h.deriv
  have hf'' : deriv (deriv f) x = deriv (deriv χ) (x/R)/R^2 := by
    rw [funext hf']
    have h := (((hχ'.differentiable (by norm_num) (x/R)).hasDerivAt).comp x
      ((hasDerivAt_id x).div_const R)).div_const R
    simpa only [Function.comp_apply,one_div,← div_div,mul_comm R R,pow_two,
      div_eq_mul_inv,one_mul,mul_inv_rev,mul_assoc] using h.deriv
  have h₁ : |deriv f x| ≤ Dχ/R := by
    rw [hf',abs_div,abs_of_pos hR]
    exact div_le_div_of_nonneg_right (hDχ _) hR.le
  have h₂ : |deriv (deriv f) x| ≤ Eχ/R^2 := by
    rw [hf'',abs_div,abs_of_nonneg (sq_nonneg R)]
    exact div_le_div_of_nonneg_right (hEχ _) (sq_nonneg R)
  have ha₁ : 0 ≤ Dχ/R := (abs_nonneg _).trans h₁
  have ha₂ : 0 ≤ Eχ/R^2 := (abs_nonneg _).trans h₂
  change |deriv f x*absorptionSpaceDeriv w (r,x) + deriv (deriv f) x*w (r,x)/2| ≤ _
  calc
    _ ≤ |deriv f x| * |absorptionSpaceDeriv w (r,x)| +
        |deriv (deriv f) x| * |w (r,x)|/2 := by
      simpa only [abs_mul,abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
        using abs_add_le (deriv f x*absorptionSpaceDeriv w (r,x)) (deriv (deriv f) x*w (r,x)/2)
    _ ≤ (Dχ/R)*D + (Eχ/R^2)*M/2 :=
      add_le_add (mul_le_mul h₁ (hD r hr x) (abs_nonneg _) ha₁)
        (div_le_div_of_nonneg_right (mul_le_mul h₂ (hM r hr x) (abs_nonneg _) ha₂) (by norm_num))
    _ = _ := by ring

end SBM.SelectionSignedScreenCutoff
