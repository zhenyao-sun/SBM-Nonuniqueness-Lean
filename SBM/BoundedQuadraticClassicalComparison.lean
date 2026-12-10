import SBM.HeatMaximumPrinciple

open Set

namespace SBM

/-- A bounded-above classical subsolution of the quadratic absorption
equation stays below a nonnegative classical supersolution. -/
theorem bounded_quadratic_classical_le
    (u b : ℝ → ℝ → ℝ) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hU : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (hB : ContinuousOn (fun p : ℝ × ℝ ↦ b p.1 p.2) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (huS : ∀ t ∈ Icc 0 T, Differentiable ℝ (u t) ∧ Differentiable ℝ (deriv (u t)))
    (hbS : ∀ t ∈ Icc 0 T, Differentiable ℝ (b t) ∧ Differentiable ℝ (deriv (b t)))
    (huT : ∀ t ∈ Ioc 0 T, ∀ x, ∃ a, HasDerivWithinAt (fun s ↦ u s x) a (Icc 0 T) t ∧
        a ≤ deriv (deriv (u t)) x / 2 - u t x ^ 2 / 2)
    (hbT : ∀ t ∈ Ioc 0 T, ∀ x, ∃ a, HasDerivWithinAt (fun s ↦ b s x) a (Icc 0 T) t ∧
        deriv (deriv (b t)) x / 2 - b t x ^ 2 / 2 ≤ a)
    (huM : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ M)
    (hb₀ : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ b t x)
    (hinit : ∀ x, u 0 x ≤ b 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ b t x := by
  intro t ht x
  by_contra! hn
  let A := 1 + x ^ 2 + 2 * t
  have hA : 0 < A := by dsimp [A]; linarith [sq_nonneg x, ht.1]
  let ε := (u t x - b t x) / (2 * A)
  have hε : 0 < ε := div_pos (sub_pos.mpr hn) (by positivity)
  let R := max |x| (M / ε + 1)
  have hR : 0 ≤ R := (abs_nonneg x).trans (le_max_left _ _)
  have hxR : x ∈ Icc (-R) R := abs_le.mp (le_max_left _ _)
  have hRM : M ≤ ε * R ^ 2 := by
    have hh := le_max_right |x| (M / ε + 1)
    have hR₁ : 1 ≤ R := by linarith [div_nonneg hM hε.le]
    have h₁ : M / ε ≤ R ^ 2 := by nlinarith [mul_nonneg hR (show 0 ≤ R - 1 by linarith)]
    simpa only [div_mul_cancel₀ _ hε.ne', mul_comm ε] using mul_le_mul_of_nonneg_right h₁ hε.le
  let v (s y : ℝ) := u s y - b s y - ε * (1 + y ^ 2 + 2 * s)
  have hCont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Icc 0 T ×ˢ Icc (-R) R) :=
    ((hU.sub hB).mono (prod_mono_right (subset_univ _))).sub (by fun_prop)
  have hp (s y : ℝ) : HasDerivAt (fun y : ℝ ↦ ε * (1 + y ^ 2 + 2 * s)) (ε * (2 * y)) y := by
    convert ((((hasDerivAt_id y).pow 2).const_add 1).add_const (2 * s)).const_mul ε using 1
    simp
  have hvD (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) :
      HasDerivAt (v s) (deriv (u s) y - deriv (b s) y - ε * (2 * y)) y :=
    ((((huS s hs).1 y).hasDerivAt).sub (((hbS s hs).1 y).hasDerivAt)).sub (hp s y)
  have hSpace (s : ℝ) (hs : s ∈ Icc 0 T) : Differentiable ℝ (v s) :=
    fun y ↦ (hvD s hs y).differentiableAt
  have hTime (s : ℝ) (hs : s ∈ Ioc 0 T) (y : ℝ) (_ : y ∈ Ioo (-R) R) (hv : 0 < v s y) :
      ∃ d, HasDerivWithinAt (fun a ↦ v a y) d (Icc 0 T) s ∧
        d < deriv (deriv (v s)) y / 2 := by
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    obtain ⟨du, hdu, hlu⟩ := huT s hs y
    obtain ⟨db, hdb, hlb⟩ := hbT s hs y
    have hdTime : HasDerivAt (fun a : ℝ ↦ ε * (1 + y ^ 2 + 2 * a)) (ε * 2) s := by
      convert (((hasDerivAt_id s).const_mul 2).const_add (1 + y ^ 2)).const_mul ε using 1
      simp
    have hSpaceD : HasDerivAt (fun y' : ℝ ↦ ε * (2 * y')) (ε * 2) y := by
      convert ((hasDerivAt_id y).const_mul 2).const_mul ε using 1
      simp
    have hdSpace := ((((huS s hs').2 y).hasDerivAt.sub ((hbS s hs').2 y).hasDerivAt).sub
      hSpaceD).deriv
    have hh : deriv (v s) = fun y' ↦ deriv (u s) y' - deriv (b s) y' - ε * (2 * y') :=
      funext fun y' ↦ (hvD s hs' y').deriv
    change deriv (v s) = deriv (u s) - deriv (b s) - (fun y' => ε * (2 * y')) at hh
    rw [hh, hdSpace]
    refine ⟨_, (hdu.sub hdb).sub hdTime.hasDerivWithinAt, ?_⟩
    have hv' : b s y ≤ u s y := by
      dsimp [v] at hv
      have : 0 ≤ ε * (1 + y ^ 2 + 2 * s) := by
        have hs₀ : 0 ≤ s := hs'.1
        positivity
      linarith
    have hsq := pow_le_pow_left₀ (hb₀ s hs' y) hv' 2
    linarith
  have hneg := heatSubsolution_nonpos_on_rectangle_of_pos v hT hR hCont hSpace hTime
    (fun y _ ↦ by dsimp [v]; nlinarith [hinit y, mul_nonneg hε.le (sq_nonneg y)])
    (fun s h ↦ by
      have ha := huM s h (-R)
      have hb := huM s h R
      have hba := hb₀ s h (-R)
      have hbb := hb₀ s h R
      constructor <;> dsimp [v] <;> nlinarith [mul_nonneg hε.le h.1]) t ht x hxR
  have he : ε * A = (u t x - b t x) / 2 := by dsimp [ε]; field_simp
  change u t x - b t x - ε * A ≤ 0 at hneg
  rw [he] at hneg
  linarith

end SBM
