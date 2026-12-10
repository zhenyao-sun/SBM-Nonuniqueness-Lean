import SBM.MovingInteriorClock
import SBM.SelectionInteriorCutoff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Support

open Filter MeasureTheory Set
open scoped ContDiff ENat

namespace SBM.SelectionInteriorCutoff

/-- The single smooth profile used in every moving interior test. -/
noncomputable def interiorCutoffProfile : ℝ → ℝ :=
  (⟨1, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))

/-- A global extension of the archived moving cutoff with bounded derivatives
and common compact spatial support for its generator. -/
theorem exists_moving_interior_test_family
    {m θ a T : ℝ} (hm : 0 < m) (hθ : 0 ≤ θ) (haT : a ≤ T) :
    ∃ (χ : ℝ → ℝ) (f d : ℝ → ℝ → ℝ) (D L K R : ℝ),
      χ = interiorCutoffProfile ∧ ContDiff ℝ ∞ χ ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z, |z| ≤ 1 → χ z = 1) ∧ (∀ z, 2 ≤ |z| → χ z = 0) ∧
      Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
      Continuous (fun p : ℝ × ℝ => d p.1 p.2) ∧
      Continuous (fun p : ℝ × ℝ => deriv (deriv (f p.1)) p.2) ∧
      (∀ t, ContDiff ℝ 2 (f t)) ∧
      (∀ t z, HasDerivAt (fun r => f r z) (d t z) t) ∧
      (∀ t z, 0 ≤ f t z ∧ f t z ≤ 1) ∧
      (∀ t z, |d t z| ≤ D ∧ |deriv (f t) z| ≤ L ∧ |deriv (deriv (f t)) z| ≤ K) ∧
      0 < R ∧
      (∀ t z, R < |z| → f t z = 0 ∧ d t z = 0 ∧ deriv (deriv (f t)) z = 0) ∧
      (∀ t ∈ Icc a T, f t = movingCutoff χ m θ (t - a) ∧
        ∀ z, d t z = deriv (fun v => movingCutoff χ m θ v z) (t - a)) := by
  obtain ⟨h, q, hqc, hh, hBounds, hqBound, hExact⟩ := exists_bounded_moving_clock hm haT
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let χ : ℝ → ℝ := b
  have hχ : ContDiff ℝ ∞ χ := b.contDiff
  have hχ₁ : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2
  have hχ₂ : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.mp hχ₁).2
  have hχ₀ (z : ℝ) (hz : 2 ≤ |z|) : χ z = 0 :=
    b.zero_of_le_dist (by simpa [b, Real.dist_eq] using hz)
  obtain ⟨L, hL⟩ := hχ₁.continuous.abs.bddAbove_range_of_hasCompactSupport (b.hasCompactSupport.deriv.abs)
  obtain ⟨K, hK⟩ := hχ₂.continuous.abs.bddAbove_range_of_hasCompactSupport (b.hasCompactSupport.deriv.deriv.abs)
  have hL' (z : ℝ) : |deriv χ z| ≤ L := hL (mem_range_self z)
  have hK' (z : ℝ) : |deriv (deriv χ) z| ≤ K := hK (mem_range_self z)
  have hL₀ := (abs_nonneg _).trans (hL' 0)
  have hK₀ := (abs_nonneg _).trans (hK' 0)
  let J := m + (T - a) + m / 4
  let R := 2 * J ^ θ
  let M := ((m / 2) ^ θ)⁻¹
  have hhalf : 0 < m / 2 := by positivity
  have hpos (t : ℝ) : 0 < h t := hhalf.trans_le (hBounds t).1
  have hJ : 0 < J := (hpos a).trans_le (hBounds a).2
  let l (t : ℝ) := (h t ^ θ)⁻¹
  let w (t : ℝ) := -(θ * q t / h t)
  let f (t z : ℝ) := χ (l t * z)
  let d (t z : ℝ) := deriv χ (l t * z) * (w t * (l t * z))
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  have hlc : Continuous l := (hhc.rpow_const (fun _ => Or.inr hθ)).inv₀ (fun t => (Real.rpow_pos_of_pos (hpos t) _).ne')
  have hwc : Continuous w := ((continuous_const.mul hqc).div hhc (fun t => (hpos t).ne')).neg
  have hl₀ (t : ℝ) : 0 < l t := inv_pos.mpr (Real.rpow_pos_of_pos (hpos t) _)
  have hlB (t : ℝ) : l t ≤ M :=
    inv_anti₀ (Real.rpow_pos_of_pos hhalf _) (Real.rpow_le_rpow hhalf.le (hBounds t).1 hθ)
  have hwB (t : ℝ) : |w t| ≤ θ / (m / 2) := by
    dsimp only [w]
    rw [abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hθ (hqBound t).1) (hpos t).le)]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right hθ (hqBound t).2) (hpos t).le).trans
      (div_le_div_of_nonneg_left hθ hhalf (hBounds t).1)
  have hcoord : Continuous (fun p : ℝ × ℝ => l p.1 * p.2) :=
    (hlc.comp continuous_fst).mul continuous_snd
  have hfc : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := hχ.continuous.comp hcoord
  have hdc : Continuous (fun p : ℝ × ℝ => d p.1 p.2) :=
    (hχ₁.continuous.comp hcoord).mul ((hwc.comp continuous_fst).mul hcoord)
  have hfd (t : ℝ) : ContDiff ℝ 2 (f t) :=
    (hχ.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).comp (contDiff_const.mul contDiff_id)
  have hd1 (t z : ℝ) : deriv (f t) z = l t * deriv χ (l t * z) := by
    unfold f
    simpa only [smul_eq_mul] using deriv_comp_mul_left (l t) χ z
  have hd2 (t z : ℝ) : deriv (deriv (f t)) z = l t ^ 2 * deriv (deriv χ) (l t * z) := by
    rw [show deriv (f t) = fun z => l t * deriv χ (l t * z) from funext (hd1 t),
      deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
    ring
  have hLap : Continuous (fun p : ℝ × ℝ => deriv (deriv (f p.1)) p.2) := by
    simp_rw [hd2]
    exact ((hlc.comp continuous_fst).pow 2).mul (hχ₂.continuous.comp hcoord)
  have hTime (t z : ℝ) : HasDerivAt (fun r => f r z) (d t z) t := by
    have hp := (hh t).rpow_const (p := θ) (Or.inl (hpos t).ne')
    have hD := (hp.inv (Real.rpow_pos_of_pos (hpos t) θ).ne').mul_const z
    have he := (hχ.differentiable (by simp) (l t * z)).hasDerivAt.comp t hD
    convert he using 1
    dsimp only [d, l, w]
    rw [Real.rpow_sub (hpos t), Real.rpow_one]
    have hn := (Real.rpow_pos_of_pos (hpos t) θ).ne'
    field_simp [hn, (hpos t).ne']
  have hoff (z : ℝ) (hz : 2 < |z|) : deriv χ z = 0 ∧ deriv (deriv χ) z = 0 :=
    profile_derivatives_off (fun x hx => b.one_of_mem_closedBall (by
      simpa [b, Metric.mem_closedBall, Real.dist_eq] using hx.le))
      (fun x hx => hχ₀ x hx.le) (Or.inr hz)
  refine ⟨χ, f, d, L * (θ / (m / 2) * 2), M * L, M ^ 2 * K, R, rfl, hχ,
    fun z => ⟨b.nonneg' z, b.le_one⟩, ?_, hχ₀, hfc, hdc, hLap, hfd, hTime,
    fun _ z => ⟨b.nonneg' _, b.le_one⟩, ?_, by dsimp [R]; positivity, ?_, ?_⟩
  · intro z hz
    exact b.one_of_mem_closedBall (by simpa [b, Metric.mem_closedBall, Real.dist_eq] using hz)
  · intro t z
    have hM : 0 ≤ M := (hl₀ t).le.trans (hlB t)
    refine ⟨?_, ?_, ?_⟩
    · by_cases hz : 2 < |l t * z|
      · simp only [d, (hoff _ hz).1, zero_mul, abs_zero]
        positivity
      · dsimp only [d]
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hL' _) (mul_le_mul (hwB t) (le_of_not_gt hz) (abs_nonneg _) (by positivity))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hL₀
    · rw [hd1, abs_mul, abs_of_pos (hl₀ t)]
      exact mul_le_mul (hlB t) (hL' _) (abs_nonneg _) hM
    · rw [hd2, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ (hl₀ t).le (hlB t) 2) (hK' _) (abs_nonneg _) (sq_nonneg _)
  · intro t z hz
    have hℓ : h t ^ θ ≤ J ^ θ := Real.rpow_le_rpow (hpos t).le (hBounds t).2 hθ
    have hp := Real.rpow_pos_of_pos (hpos t) θ
    have hz' : 2 < |l t * z| := by
      rw [abs_mul, abs_of_pos (hl₀ t)]
      dsimp only [l]
      rw [← div_eq_inv_mul, lt_div_iff₀ hp]
      exact (mul_le_mul_of_nonneg_left hℓ (by norm_num)).trans_lt hz
    have ho := hoff _ hz'
    simp [f, d, hd2, hχ₀ _ hz'.le, ho.1, ho.2]
  · intro t ht
    have hclock := (hExact t ht).1
    have hpositive : 0 < m + (t - a) := hclock ▸ hpos t
    refine ⟨?_, ?_⟩
    · funext z
      simp only [f, l, movingCutoff, hclock, div_eq_mul_inv, mul_comm]
    · intro z
      rw [movingCutoff_time_deriv hpositive (hχ.differentiable (by simp)).differentiableAt]
      simp only [d, l, w, (hExact t ht).2, hclock, mul_one, div_eq_mul_inv, mul_comm]

end SBM.SelectionInteriorCutoff
