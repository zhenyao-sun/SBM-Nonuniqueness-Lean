import SBM.SelectionSignProjection

open Finset
open scoped BigOperators InnerProductSpace

namespace SBM.SelectionSignOrthogonality

open SBM.SelectionSignProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem signMean_inner_left {n : ℕ} (f : Signs n → E) (x : E) :
    signMean (fun s => ⟪f s, x⟫_ℝ) = ⟪signMean f, x⟫_ℝ := by
  simp only [signMean, sum_inner, real_inner_smul_left, smul_eq_mul]

theorem signMean_inner_right {n : ℕ} (f : Signs n → E) (x : E) :
    signMean (fun s => ⟪x, f s⟫_ℝ) = ⟪x, signMean f⟫_ℝ := by
  simp only [signMean, inner_sum, real_inner_smul_right, smul_eq_mul]

theorem signMean_mul {n : ℕ} (c : ℝ) (f : Signs n → ℝ) :
    signMean (fun s => c * f s) = c * signMean f := signMean_smul c f

/-- The Doob increment of the finite conditional sign means. -/
noncomputable def signIncrement {n : ℕ} (f : Signs n → E) (k : ℕ) (s : Signs n) : E :=
  signProjection n (k + 1) f s - signProjection n k f s

/-- Distinct revealed signs have orthogonal increments in mean. Test the
later increment against the earlier one, which is already known at both
later projection levels. -/
theorem signIncrement_orthogonal {n i j : ℕ} (hij : i < j) (f : Signs n → E) :
    signMean (fun s => ⟪signIncrement f i s, signIncrement f j s⟫_ℝ) = 0 := by
  let T : Signs n → E →ₗ[ℝ] ℝ := fun s =>
    { toFun := fun x => ⟪signIncrement f i s, x⟫_ℝ
      map_add' := fun x y => inner_add_right _ x y
      map_smul' := fun c x => real_inner_smul_right _ x c }
  have hT (k : ℕ) (hik : i + 1 ≤ k) (s t : Signs n)
      (h : ∀ l : Fin n, l.val < k → s l = t l) : T s = T t := by
    have he : signIncrement f i s = signIncrement f i t := by
      unfold signIncrement
      rw [signProjection_eq_of_prefix f (fun l hl => h l (hl.trans_le hik)),
        signProjection_eq_of_prefix f (fun l hl => h l (by omega))]
    ext x
    change ⟪signIncrement f i s, x⟫_ℝ = ⟪signIncrement f i t, x⟫_ℝ
    rw [he]
  change signMean (fun s => T s (signProjection n (j + 1) f s -
    signProjection n j f s)) = 0
  simp_rw [map_sub, signMean_sub, signMean_test_projection f T (hT (j + 1) (by omega)),
    signMean_test_projection f T (hT j (by omega)), sub_self]

/-- Variance at fixed white noise and proposal uniforms. -/
noncomputable def signVariance {n : ℕ} (f : Signs n → E) : ℝ :=
  signMean (fun s => ‖f s - signMean f‖ ^ 2)

theorem signMean_norm_sub {n : ℕ} (f : Signs n → E) (x : E) :
    signMean (fun s => ‖f s - x‖ ^ 2) =
      signMean (fun s => ‖f s‖ ^ 2) - 2 * ⟪signMean f, x⟫_ℝ + ‖x‖ ^ 2 := by
  simp_rw [norm_sub_sq_real, signMean_add, signMean_sub, signMean_mul,
    signMean_inner_left, signMean_const]

theorem signVariance_eq {n : ℕ} (f : Signs n → E) :
    signVariance f = signMean (fun s => ‖f s‖ ^ 2) - ‖signMean f‖ ^ 2 := by
  rw [signVariance, signMean_norm_sub, real_inner_self_eq_norm_sq]
  ring

theorem norm_midpoint_sq (x y : E) :
    ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - ‖x - y‖ ^ 2 / 4 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
    norm_add_sq_real, norm_sub_sq_real]
  ring

theorem signVariance_succ {n : ℕ} (f : Signs (n + 1) → E) :
    signVariance f =
      (signVariance (fun t => f (Fin.cons true t)) + signVariance (fun t => f (Fin.cons false t))) / 2 +
      ‖signMean (fun t => f (Fin.cons true t)) - signMean (fun t => f (Fin.cons false t))‖ ^ 2 / 4 := by
  rw [signVariance_eq f, signVariance_eq (fun t => f (Fin.cons true t)),
    signVariance_eq (fun t => f (Fin.cons false t)),
    signMean_succ (fun s => ‖f s‖ ^ 2), signMean_succ f, norm_midpoint_sq, smul_eq_mul]
  ring

/-- Sum of the individual sign-difference energies. This gives the
factor one quarter in the variance of the single field. -/
theorem signVariance_eq_sum {n : ℕ} (f : Signs n → E) :
    signVariance f = (1 / 4 : ℝ) * ∑ i : Fin n,
      signMean (fun s => ‖branchDifference n i.val f s‖ ^ 2) := by
  induction n with
  | zero =>
    simp [signVariance, signMean_zero_dim f (fun i => Fin.elim0 i)]
    have hs : ∀ s : Signs 0, f s = f (fun i => Fin.elim0 i) :=
      fun s => congrArg f (Subsingleton.elim _ _)
    simp only [hs, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), signMean_const]
  | succ n ih =>
    rw [signVariance_succ, ih (fun t => f (Fin.cons true t)),
      ih (fun t => f (Fin.cons false t)), Fin.sum_univ_succ]
    simp only [Fin.val_zero, branchDifference, signMean_const]
    have hsucc (i : Fin n) :
        signMean (fun s => ‖branchDifference (n + 1) i.succ.val f s‖ ^ 2) =
          (1 / 2 : ℝ) *
            (signMean (fun s => ‖branchDifference n i.val (fun t => f (Fin.cons true t)) s‖ ^ 2) +
             signMean (fun s => ‖branchDifference n i.val (fun t => f (Fin.cons false t)) s‖ ^ 2)) := by
      rw [signMean_succ]
      simp only [Fin.val_succ, branchDifference, Fin.cons_zero, Fin.tail_cons, smul_eq_mul]
    simp only [hsucc, ← mul_sum, sum_add_distrib]
    ring

/-- Two independent uniform sign arrays at the same base data have
mean squared distance equal to twice the one-field variance. -/
theorem independent_sign_distance {n : ℕ} (f : Signs n → E) :
    signMean (fun t => signMean (fun s => ‖f s - f t‖ ^ 2)) = 2 * signVariance f := by
  simp_rw [signMean_norm_sub f]
  rw [signMean_add, signMean_sub, signMean_const, signMean_mul, signMean_inner_right,
    real_inner_self_eq_norm_sq, signVariance_eq]
  ring

/-- The exact factor one half in the two-field separation identity. -/
theorem independent_sign_distance_eq_sum {n : ℕ} (f : Signs n → E) :
    signMean (fun t => signMean (fun s => ‖f s - f t‖ ^ 2)) =
      (1 / 2 : ℝ) * ∑ i : Fin n, signMean (fun s => ‖branchDifference n i.val f s‖ ^ 2) := by
  rw [independent_sign_distance, signVariance_eq_sum]
  ring

end SBM.SelectionSignOrthogonality
