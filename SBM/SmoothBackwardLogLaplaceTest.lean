import SBM.BackwardAbsorptionLogLaplaceTest
import SBM.AbsorptionTestSmoothSpatial

open MeasureTheory Set
open scoped ContDiff

namespace SBM

/-- Compactly supported nonnegative smooth data admit the actual
deterministic backward test of the log-Laplace identity. All orders
of spatial derivative are continuous and bounded on the closed slab. -/
theorem exists_smoothBackwardLogLaplaceTest {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcompact : HasCompactSupport f) (hf₀ : ∀ x, 0 ≤ f x) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ (0 : ℝ), ∃ u : ℝ × ℝ → ℝ, Measurable u ∧
      (∀ p ∈ Ici 0 ×ˢ (univ : Set ℝ), u p ∈ Icc 0 M ∧
        u p = quadraticAbsorptionMap f u 0 p.1 p.2) ∧
      BackwardAbsorptionLogLaplaceTest f (backwardAbsorptionTest T u) T M ∧
      (∀ r ∈ Icc 0 T, ContDiff ℝ ∞ (fun x => backwardAbsorptionTest T u (r, x))) ∧
      ∀ n, ContinuousOn (absorptionSpaceDerivN (backwardAbsorptionTest T u) n)
        (Icc 0 T ×ˢ (univ : Set ℝ)) ∧
          ∃ D ≥ (0 : ℝ), ∀ p ∈ Icc 0 T ×ˢ (univ : Set ℝ),
            |absorptionSpaceDerivN (backwardAbsorptionTest T u) n p| ≤ D := by
  have hF := bounded_iteratedDeriv_of_compact_support hf hcompact
  obtain ⟨M, hM, hMf⟩ := hF 0
  obtain ⟨D, _, hD⟩ := hF 1
  obtain ⟨E, _, hE⟩ := hF 2
  have hfM (x : ℝ) : f x ∈ Icc 0 M :=
    ⟨hf₀ x, (le_abs_self _).trans (by simpa only [iteratedDeriv_zero] using hMf x)⟩
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨u, hu, hmild, htest⟩ := exists_backwardAbsorptionLogLaplaceTest hf₂ hT hfM
    (by simpa only [iteratedDeriv_one] using hD)
    (by simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using hE)
  have hR (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) : |u (s, x)| ≤ M := by
    have h := (hmild (s, x) ⟨hs.1, mem_univ _⟩).1
    exact (abs_of_nonneg h.1).trans_le h.2
  obtain ⟨hs, hC⟩ := quadraticAbsorption_smoothSpatial_closed hf hF hu hM hR
    (fun s hs x => (hmild (s, x) ⟨hs.1, mem_univ _⟩).2)
  have hr (r : ℝ) (hr : r ∈ Icc 0 T) : T - r ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
  refine ⟨M, hM, u, hu, hmild, htest, fun r h => hs _ (hr r h), fun n => ?_⟩
  let S := Icc (0 : ℝ) T ×ˢ (univ : Set ℝ)
  let rev (p : ℝ × ℝ) := (T - p.1, p.2)
  have hrev : MapsTo rev S S := fun p hp => ⟨hr p.1 hp.1, hp.2⟩
  have hc : Continuous rev := by unfold rev; fun_prop
  obtain ⟨hn, D, hD, hb⟩ := hC n
  exact ⟨hn.comp hc.continuousOn hrev, D, hD, fun p hp => hb (rev p) (hrev hp)⟩

/-- The terminal slice retains the prescribed data at every order. -/
theorem BackwardAbsorptionLogLaplaceTest.terminal_spatialDerivative
    {f : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {T M : ℝ} (h : BackwardAbsorptionLogLaplaceTest f G T M)
    (n : ℕ) (x : ℝ) :
    absorptionSpaceDerivN G n (T, x) = iteratedDeriv n f x := by
  rw [absorptionSpaceDerivN, show (fun y => G (T, y)) = f from funext h.terminal]

/-- A static cutoff contributes precisely the two usual spatial product
terms to the backward generator. The identity holds through both
endpoints using the closed-interval time derivative. -/
theorem BackwardAbsorptionLogLaplaceTest.cutoff_time_derivative
    {f χ : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {T M : ℝ}
    (h : BackwardAbsorptionLogLaplaceTest f G T M) (hχ : ContDiff ℝ 2 χ)
    {r : ℝ} (hr : r ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => χ x * G (s, x))
      (χ x * G (r, x) ^ 2 / 2 + deriv χ x * absorptionSpaceDeriv G (r, x) +
        deriv (deriv χ) x * G (r, x) / 2 -
        absorptionSpaceDeriv (absorptionSpaceDeriv (fun p => χ p.2 * G p)) (r, x) / 2)
      (Icc 0 T) r := by
  let v (y : ℝ) := G (r, y)
  have hv : ContDiff ℝ 2 v := h.spatial.slices r hr
  have hχ₁ : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp hχ).2.2
  have hv₁ : ContDiff ℝ 1 (deriv v) := (contDiff_succ_iff_deriv.mp hv).2.2
  have hDχ (y : ℝ) := (hχ.differentiable (by norm_num) y).hasDerivAt
  have hDv (y : ℝ) := (hv.differentiable (by norm_num) y).hasDerivAt
  have hprod : deriv (fun y => χ y * v y) =
      fun y => deriv χ y * v y + χ y * deriv v y := funext fun y =>
    ((hDχ y).mul (hDv y)).deriv
  have hprod₂ : deriv (deriv (fun y => χ y * v y)) x =
      deriv (deriv χ) x * v x + deriv χ x * deriv v x +
        (deriv χ x * deriv v x + χ x * deriv (deriv v) x) := by
    rw [hprod]
    exact ((((hχ₁.differentiable (by norm_num) x).hasDerivAt).mul (hDv x)).add
      ((hDχ x).mul ((hv₁.differentiable (by norm_num) x).hasDerivAt))).deriv
  have he := (h.time r hr x).const_mul (χ x)
  convert he using 1
  change χ x * v x ^ 2 / 2 + deriv χ x * deriv v x + deriv (deriv χ) x * v x / 2 -
    deriv (deriv (fun y => χ y * v y)) x / 2 =
      χ x * (v x ^ 2 / 2 - deriv (deriv v) x / 2)
  rw [hprod₂]
  ring

/-- The two cutoff errors have the uniform inverse-radius and
inverse-square-radius bounds used in the backward test argument. -/
theorem BackwardAbsorptionLogLaplaceTest.scaled_cutoff_error_bound
    {f χ : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {T M : ℝ}
    (h : BackwardAbsorptionLogLaplaceTest f G T M) (hχ : ContDiff ℝ 2 χ)
    {Dχ Eχ : ℝ} (hDχ : ∀ y, |deriv χ y| ≤ Dχ)
    (hEχ : ∀ y, |deriv (deriv χ) y| ≤ Eχ) :
    ∃ D ≥ (0 : ℝ), ∀ {R : ℝ}, 0 < R → ∀ r ∈ Icc 0 T, ∀ x,
      |deriv (fun y => χ (y / R)) x * absorptionSpaceDeriv G (r, x) +
        deriv (deriv (fun y => χ (y / R))) x * G (r, x) / 2| ≤
          Dχ * D / R + Eχ * M / (2 * R ^ 2) := by
  obtain ⟨D, hD, hDG⟩ := h.spatial.first_bound
  refine ⟨D, hD, ?_⟩
  intro R hR r hr x
  let χR (y : ℝ) := χ (y / R)
  have hχ₁ : ContDiff ℝ 1 (deriv χ) := (contDiff_succ_iff_deriv.mp hχ).2.2
  have hd₁ (y : ℝ) : deriv χR y = deriv χ (y / R) / R := by
    have h := ((hχ.differentiable (by norm_num) (y / R)).hasDerivAt).comp y
      ((hasDerivAt_id y).div_const R)
    simpa only [χR, Function.comp_apply, div_eq_mul_inv, one_mul] using h.deriv
  have hd₂ : deriv (deriv χR) x = deriv (deriv χ) (x / R) / R ^ 2 := by
    rw [show deriv χR = (fun y => deriv χ (y / R) / R) from funext hd₁]
    have hh := (((hχ₁.differentiable (by norm_num) (x / R)).hasDerivAt).comp x
      ((hasDerivAt_id x).div_const R)).div_const R
    simpa only [Function.comp_apply, one_div, ← div_div, mul_comm R R, pow_two,
      div_eq_mul_inv, one_mul, mul_inv_rev, mul_assoc] using hh.deriv
  have hB₁ : |deriv χR x| ≤ Dχ / R := by
    rw [hd₁, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (hDχ _) hR.le
  have hB₂ : |deriv (deriv χR) x| ≤ Eχ / R ^ 2 := by
    rw [hd₂, abs_div, abs_of_nonneg (sq_nonneg R)]
    exact div_le_div_of_nonneg_right (hEχ _) (sq_nonneg R)
  have hG := h.nonneg_bounded (r, x) ⟨hr, mem_univ _⟩
  change |deriv χR x * absorptionSpaceDeriv G (r, x) + deriv (deriv χR) x * G (r, x) / 2| ≤ _
  calc
    _ ≤ |deriv χR x| * |absorptionSpaceDeriv G (r, x)| +
        |deriv (deriv χR) x| * G (r, x) / 2 := by
      simpa only [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hG.1] using
        abs_add_le (deriv χR x * absorptionSpaceDeriv G (r, x))
          (deriv (deriv χR) x * G (r, x) / 2)
    _ ≤ (Dχ / R) * D + (Eχ / R ^ 2) * M / 2 := by
      apply add_le_add
      · exact mul_le_mul hB₁ (hDG (r, x) ⟨hr, mem_univ _⟩) (abs_nonneg _) ((abs_nonneg _).trans hB₁)
      · exact div_le_div_of_nonneg_right
          (mul_le_mul hB₂ hG.2 hG.1 ((abs_nonneg _).trans hB₂)) (by norm_num)
    _ = _ := by ring

end SBM
