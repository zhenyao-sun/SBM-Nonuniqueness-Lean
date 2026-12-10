import SBM.SelectionAnnularMass
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Set Filter
open scoped Topology

namespace SBM.SelectionInteriorCutoff

/-- The cutoff evaluated in the rescaled spatial coordinate. -/
noncomputable def movingCutoff (χ : ℝ → ℝ) (m θ v y : ℝ) : ℝ :=
  χ (y / (m + v) ^ θ)

/-- A smooth profile which is constant inside and outside its
transition has both derivatives zero away from the closed annulus. -/
theorem profile_derivatives_off {χ : ℝ → ℝ}
    (hin : ∀ z : ℝ, |z| < 1 → χ z = 1) (hout : ∀ z : ℝ, 2 < |z| → χ z = 0)
    {z : ℝ} (hz : |z| < 1 ∨ 2 < |z|) :
    deriv χ z = 0 ∧ deriv (deriv χ) z = 0 := by
  have local_const {x k : ℝ} (h : ∀ᶠ u in 𝓝 x, χ u = k) : deriv χ x = 0 := by
    simpa using (show χ =ᶠ[𝓝 x] fun _ => k from h).deriv_eq
  rcases hz with hz | hz
  · have hN {x : ℝ} (hx : |x| < 1) : ∀ᶠ u in 𝓝 x, |u| < 1 :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hx
    exact ⟨local_const ((hN hz).mono hin),
      by simpa using (show deriv χ =ᶠ[𝓝 z] fun _ => 0 from
        (hN hz).mono fun _ hx => local_const ((hN hx).mono hin)).deriv_eq⟩
  · have hN {x : ℝ} (hx : 2 < |x|) : ∀ᶠ u in 𝓝 x, 2 < |u| :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hx
    exact ⟨local_const ((hN hz).mono hout),
      by simpa using (show deriv χ =ᶠ[𝓝 z] fun _ => 0 from
        (hN hz).mono fun _ hx => local_const ((hN hx).mono hout)).deriv_eq⟩

theorem movingCutoff_time_deriv {χ : ℝ → ℝ} {m θ v y : ℝ} (hh : 0 < m + v)
    (hχ : DifferentiableAt ℝ χ (y / (m + v) ^ θ)) :
    deriv (fun w => movingCutoff χ m θ w y) v =
      deriv χ (y / (m + v) ^ θ) * (-(θ / (m + v)) * (y / (m + v) ^ θ)) := by
  let H := m + v
  have hH : 0 < H := hh
  have hA := ((hasDerivAt_id v).const_add m).rpow_const (p := θ) (Or.inl hH.ne')
  have hB := (hasDerivAt_const v y).div hA (Real.rpow_pos_of_pos hH θ).ne'
  have hC := (hχ.hasDerivAt.comp v hB).deriv
  change deriv (fun w => movingCutoff χ m θ w y) v = _ at hC
  rw [hC]
  have hsub : H ^ (θ - 1) = H ^ θ / H := by rw [Real.rpow_sub hH, Real.rpow_one]
  change _ * ((0 * H ^ θ - y * (1 * θ * H ^ (θ - 1))) / (H ^ θ) ^ 2) = _
  rw [hsub]
  change _ * _ = deriv χ (y / H ^ θ) * (-(θ / H) * (y / H ^ θ))
  field_simp [hH.ne', (Real.rpow_pos_of_pos hH θ).ne']
  ring

theorem movingCutoff_space_deriv₂ (χ : ℝ → ℝ) (m θ v y : ℝ) :
    deriv (deriv (movingCutoff χ m θ v)) y =
      ((m + v) ^ θ)⁻¹ ^ 2 * deriv (deriv χ) (y / (m + v) ^ θ) := by
  let a := ((m + v) ^ θ)⁻¹
  have he : movingCutoff χ m θ v = fun z => χ (a * z) := by
    ext z
    simp [movingCutoff, a, div_eq_mul_inv, mul_comm]
  rw [he, show deriv (fun z => χ (a * z)) = (fun z => a * deriv χ (a * z)) from
    funext fun z => by simpa only [smul_eq_mul] using deriv_comp_mul_left a χ z]
  rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  change a * (a * deriv (deriv χ) (a * y)) = a ^ 2 * deriv (deriv χ) _
  rw [show a * y = y / (m + v) ^ θ by simp [a, div_eq_mul_inv, mul_comm], pow_two]
  ring

/-- The heat generator of the moving cutoff is supported on the
moving annulus, with coefficient at most a constant over shifted time. -/
theorem movingCutoff_generator_le {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    (hin : ∀ z : ℝ, |z| < 1 → χ z = 1) (hout : ∀ z : ℝ, 2 < |z| → χ z = 0)
    {K₁ K₂ m θ v y : ℝ} (h₁ : ∀ z, |deriv χ z| ≤ K₁)
    (h₂ : ∀ z, |deriv (deriv χ) z| ≤ K₂) (hθ : 0 ≤ θ) (hθ' : 2 * θ ≤ 1)
    (hh : 0 < m + v) (hh₁ : m + v ≤ 1) :
    |deriv (fun w => movingCutoff χ m θ w y) v +
        (1 / 2) * deriv (deriv (movingCutoff χ m θ v)) y| ≤
      {z : ℝ | (m + v) ^ θ ≤ |z| ∧ |z| ≤ 2 * (m + v) ^ θ}.indicator
        (fun _ => (2 * θ * K₁ + K₂ / 2) / (m + v)) y := by
  let H := m + v
  let r := H ^ θ
  let z := y / r
  have hr : 0 < r := Real.rpow_pos_of_pos hh θ
  have h₁₀ : 0 ≤ K₁ := (abs_nonneg _).trans (h₁ z)
  have h₂₀ : 0 ≤ K₂ := (abs_nonneg _).trans (h₂ z)
  rw [movingCutoff_time_deriv hh (hχ _), movingCutoff_space_deriv₂]
  change |deriv χ z * (-(θ / H) * z) + 1 / 2 * (r⁻¹ ^ 2 * deriv (deriv χ) z)| ≤ _
  have hz : |z| = |y| / r := by dsimp [z]; rw [abs_div, abs_of_pos hr]
  by_cases hA : y ∈ {z : ℝ | r ≤ |z| ∧ |z| ≤ 2 * r}
  · rw [indicator_of_mem hA]
    have hz₂ : |z| ≤ 2 := by
      rw [hz, div_le_iff₀ hr]
      exact hA.2
    have htime : |deriv χ z * (-(θ / H) * z)| ≤ K₁ * (θ / H * 2) := by
      simp only [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ θ / H from div_nonneg hθ hh.le)]
      exact mul_le_mul (h₁ _) (mul_le_mul_of_nonneg_left hz₂ (div_nonneg hθ hh.le))
        (by positivity) h₁₀
    have hspace : r⁻¹ ^ 2 ≤ H⁻¹ := by
      dsimp [r]
      rw [inv_pow, ← Real.rpow_mul_natCast hh.le, ← Real.rpow_neg hh.le,
        ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh₁ (by norm_num; linarith)
    have hscaled : |1 / 2 * (r⁻¹ ^ 2 * deriv (deriv χ) z)| ≤ 1 / 2 * (H⁻¹ * K₂) := by
      simp only [abs_mul, abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) by norm_num),
        abs_of_nonneg (sq_nonneg (r⁻¹))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hspace (h₂ _) (abs_nonneg _) (by positivity)) (by norm_num)
    exact (abs_add_le _ _).trans ((add_le_add htime hscaled).trans_eq (by
      change _ = _ / H
      ring))
  · rw [indicator_of_notMem hA]
    have hz' : |z| < 1 ∨ 2 < |z| := by
      change ¬ (r ≤ |y| ∧ |y| ≤ 2 * r) at hA
      rw [not_and_or, not_le, not_le] at hA
      rw [hz]
      exact hA.imp (fun h => (div_lt_iff₀ hr).2 (by simpa using h))
        (fun h => (lt_div_iff₀ hr).2 h)
    obtain ⟨hD₁, hD₂⟩ := profile_derivatives_off hin hout hz'
    rw [hD₁, hD₂]
    simp

end SBM.SelectionInteriorCutoff
