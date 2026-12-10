import SBM.OrnsteinUhlenbeckPotentialGenerator

open Filter Set
open scoped Topology NNReal

namespace SBM

private theorem norm_ouKilled_exponential_step_iterate {F : ℝ → ℝ}
    (hF : Measurable F) {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B)
    (s : ℝ≥0) {q : ℝ} (hq : q ∈ Icc 0 1) (f : GaussianL2) (n : ℕ) :
    ‖ouKilledL2Semigroup hF hFB (n • s) f - q ^ n • f‖ ≤
      (n : ℝ) * ‖ouKilledL2Semigroup hF hFB s f - q • f‖ := by
  let T := ouKilledL2Semigroup hF hFB
  change ‖T (n • s) f - q ^ n • f‖ ≤ (n : ℝ) * ‖T s f - q • f‖
  induction n with
  | zero =>
    rw [zero_nsmul, show T 0 = ContinuousLinearMap.id ℝ GaussianL2 from ouKilledL2Semigroup_zero hF hFB]
    simp
  | succ n ih =>
    let e := T (n • s) f - q ^ n • f
    let r := T s f - q • f
    have hstep : T ((n + 1) • s) f - q ^ (n + 1) • f = T s e + q ^ n • r := by
      rw [succ_nsmul', show T (s + n • s) = (T s).comp (T (n • s)) from
        ouKilledL2Semigroup_add hF hFB s (n • s), ContinuousLinearMap.comp_apply]
      simp only [e, r, map_sub, map_smul, smul_sub, smul_smul, pow_succ]
      abel
    have hn : ‖q ^ n • r‖ ≤ ‖r‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq.1 _)]
      exact mul_le_of_le_one_left (norm_nonneg r) (pow_le_one₀ hq.1 hq.2)
    rw [hstep]
    calc
      _ ≤ ‖T s e‖ + ‖q ^ n • r‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * ‖r‖ + ‖r‖ :=
        add_le_add ((norm_ouKilledL2Semigroup_apply_le hF hFB s e).trans ih) hn
      _ = _ := by push_cast; ring

/-- The finite-time eigenvector residual is at most elapsed time times
the infinitesimal residual. This estimate follows by subdividing time and
using contractivity at each step. -/
theorem norm_ouKilledL2Semigroup_eigenvector_residual_le {F : ℝ → ℝ}
    (hF : Measurable F) {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B)
    {ell : ℝ} (hell : 0 ≤ ell) {f g : GaussianL2}
    (hgen : Tendsto (fun s : ℝ => s⁻¹ •
      (ouKilledL2Semigroup hF hFB (Real.toNNReal s) f - f)) (𝓝[>] 0) (𝓝 g))
    (t : ℝ≥0) :
    ‖ouKilledL2Semigroup hF hFB t f - Real.exp (-ell * (t : ℝ)) • f‖ ≤
      (t : ℝ) * ‖g + ell • f‖ := by
  let T := ouKilledL2Semigroup hF hFB
  rcases eq_or_lt_of_le t.2 with ht | ht
  · have ht' : t = 0 := Subtype.ext ht.symm
    simp [ht']
  let s (n : ℕ) : ℝ := (t : ℝ) * (1 / ((n : ℝ) + 1))
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hs₀ : Tendsto s atTop (𝓝 (0 : ℝ)) := by
    simpa only [s, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (t : ℝ)
  have hsr : Tendsto s atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs₀, Eventually.of_forall hs⟩
  have hdiff : HasDerivAt (fun v : ℝ => Real.exp (-ell * v)) (-ell) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-ell)).exp
  have hscalar : Tendsto (fun v : ℝ => v⁻¹ * (Real.exp (-ell * v) - 1)) (𝓝[>] 0) (𝓝 (-ell)) := by
    simpa only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul] using hdiff.tendsto_slope_zero_right
  have hr : Tendsto (fun v : ℝ =>
      v⁻¹ • (T (Real.toNNReal v) f - Real.exp (-ell * v) • f)) (𝓝[>] 0) (𝓝 (g + ell • f)) := by
    have h := hgen.sub (hscalar.smul (tendsto_const_nhds (x := f)))
    have he (v : ℝ) : v⁻¹ • (T (Real.toNNReal v) f - f) -
        (v⁻¹ * (Real.exp (-ell * v) - 1)) • f =
        v⁻¹ • (T (Real.toNNReal v) f - Real.exp (-ell * v) • f) := by
      simp only [mul_sub, sub_smul, mul_one, smul_sub, smul_smul]
      abel
    simpa only [← he, neg_smul, sub_neg_eq_add] using h.congr (fun v => he v)
  apply ge_of_tendsto ((hr.comp hsr).norm.const_mul (t : ℝ))
  refine Eventually.of_forall fun n => ?_
  let u := Real.toNNReal (s n)
  let q := Real.exp (-ell * s n)
  have hu : (u : ℝ) = s n := Real.coe_toNNReal _ (hs n).le
  have hsum : (n + 1) • u = t := by
    apply NNReal.eq
    rw [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, hu]
    dsimp [s]
    push_cast
    field_simp
  have hq : q ∈ Icc 0 1 := ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hell) (hs n).le)⟩
  have hpow : q ^ (n + 1) = Real.exp (-ell * (t : ℝ)) := by
    rw [show q = Real.exp (-ell * s n) from rfl, ← Real.exp_nat_mul]
    congr 1
    have h := congrArg (fun v : ℝ≥0 => (v : ℝ)) hsum
    dsimp only at h
    rw [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, hu] at h
    rw [← h]
    ring
  have h := norm_ouKilled_exponential_step_iterate hF hFB u hq f (n + 1)
  rw [hsum, hpow] at h
  change _ ≤ (t : ℝ) * ‖(s n)⁻¹ • (T u f - q • f)‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hs n)), ← mul_assoc]
  have he : (t : ℝ) * (s n)⁻¹ = (n + 1 : ℕ) := by
    apply (mul_inv_eq_iff_eq_mul₀ (hs n).ne').mpr
    dsimp [s]
    push_cast
    field_simp
  rwa [he]

end SBM
