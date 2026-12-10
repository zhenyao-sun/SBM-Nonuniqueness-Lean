import SBM.OrnsteinUhlenbeckCompactEndpointBounds
import SBM.HeatFlowLogarithmicConjugation

open MeasureTheory Set

namespace SBM

/-- Change a stationary killed OU density relative to the standard Gaussian
into a physical Lebesgue density from an initial spatial point. -/
noncomputable def pointSourcePhysicalStationaryKernel (F : ℝ → ℝ)
    (B a s y z : ℝ) : ℝ :=
  heatKernel 1 (z / Real.sqrt s) / Real.sqrt s *
    ouKilledReferenceKernel F B (Real.log s - Real.log a)
      (z / Real.sqrt s) (y / Real.sqrt a)

private theorem physicalKernel_gaussian_lower {x R : ℝ} (hx : |x| ≤ R) :
    heatKernel 1 R ≤ heatKernel 1 x := by
  have hs : x ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  simp only [heatKernel, if_pos zero_lt_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith)

theorem freeOUReferenceKernel_physical {a s : ℝ} (ha : 0 < a) (has : a < s)
    (y z : ℝ) :
    heatKernel 1 (z / Real.sqrt s) / Real.sqrt s *
      freeOUReferenceKernel (Real.log s - Real.log a)
        (z / Real.sqrt s) (y / Real.sqrt a) = heatKernel (s - a) (z - y) := by
  let l := Real.log s - Real.log a
  let A := Real.sqrt a
  let S := Real.sqrt s
  have hs := ha.trans has
  have hA : 0 < A := Real.sqrt_pos.mpr ha
  have hS : 0 < S := Real.sqrt_pos.mpr hs
  have hl : 0 < l := sub_pos.mpr (Real.log_lt_log ha has)
  have hex : Real.exp (-l) = a / s := by
    rw [show -l = Real.log a - Real.log s by dsimp [l]; ring,
      Real.exp_sub, Real.exp_log ha, Real.exp_log hs]
  have hm : ouMean l = A / S := by
    have hm₂ : ouMean l ^ 2 = Real.exp (-l) := by
      rw [ouMean, pow_two, ← Real.exp_add]
      congr 1
      ring
    have he : ouMean l ^ 2 = (A / S) ^ 2 := by
      rw [hm₂, hex, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hs.le]
    nlinarith [ouMean_pos l, show 0 ≤ A / S by positivity]
  have hvar : ouVariance l = (s - a) / s := by
    rw [ouVariance, hex, sub_div, div_self hs.ne']
  change heatKernel 1 (z / S) / S * freeOUReferenceKernel l (z / S) (y / A) = _
  rw [freeOUReferenceKernel_symm hl, freeOUReferenceKernel_eq_density, ouDensity, hm, hvar,
    heatKernel_sq_scale hS (div_pos (sub_pos.mpr has) hs), Real.sq_sqrt hs.le,
    div_mul_cancel₀ _ hs.ne']
  have hh : S * (z / S - A / S * (y / A)) = z - y := by
    field_simp [hS.ne', hA.ne']
  rw [hh]
  field_simp [(heatKernel_pos zero_lt_one (z / S)).ne', hS.ne']

/-- The converted stationary physical kernel is positive and bounded by the
free point-source Gaussian at every positive lag. -/
theorem pointSourcePhysicalStationaryKernel_bounds {F : ℝ → ℝ} (hF : Measurable F)
    {B a s : ℝ} (hFB : ∀ x, F x ∈ Icc 0 B) (ha : 0 < a) (has : a < s) (y z : ℝ) :
    pointSourcePhysicalStationaryKernel F B a s y z ∈
      Ioc 0 (heatKernel (s - a) (z - y)) := by
  have hr := sub_pos.mpr (Real.log_lt_log ha has)
  have h := ouKilledReferenceKernel_bounds hF hFB hr (z / Real.sqrt s) (y / Real.sqrt a)
  have hp : 0 < heatKernel 1 (z / Real.sqrt s) / Real.sqrt s :=
    div_pos (heatKernel_pos zero_lt_one _) (Real.sqrt_pos.mpr (ha.trans has))
  refine ⟨mul_pos hp ((mul_pos (Real.exp_pos _) (freeOUReferenceKernel_pos hr _ _)).trans_le h.1), ?_⟩
  refine (mul_le_mul_of_nonneg_left h.2 hp.le).trans_eq ?_
  exact freeOUReferenceKernel_physical ha has y z

/-- Compact endpoint bounds in physical coordinates, with the power
`(a/s)^ell` and the Lebesgue normalization `1 / sqrt s`. -/
theorem pointSourcePhysicalStationaryKernel_two_sided_compact {F : ℝ → ℝ}
    {B ell : ℝ}
    (h : ∀ R : ℝ, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ r ≥ Real.log 4, ∀ x y,
      |x| ≤ R → |y| ≤ R → ouKilledReferenceKernel F B r x y ∈
        Icc (c * Real.exp (-ell * r)) (C * Real.exp (-ell * r))) :
    ∀ R : ℝ, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {a s y z : ℝ}, 0 < a → 4 * a ≤ s →
      |y| ≤ R * Real.sqrt a → |z| ≤ R * Real.sqrt s →
      pointSourcePhysicalStationaryKernel F B a s y z ∈
        Icc (c / Real.sqrt s * (a / s) ^ ell) (C / Real.sqrt s * (a / s) ^ ell) := by
  intro R
  obtain ⟨c, hc, C, hC, hb⟩ := h R
  refine ⟨heatKernel 1 R * c, mul_pos (heatKernel_pos zero_lt_one _) hc,
    heatKernel 1 0 * C, mul_pos (heatKernel_pos zero_lt_one _) hC, ?_⟩
  intro a s y z ha hs hy hz
  have hs' : 0 < s := by linarith
  have hA := Real.sqrt_pos.mpr ha
  have hS := Real.sqrt_pos.mpr hs'
  have hb₀ : Real.log 4 ≤ Real.log s - Real.log a := by
    have ht := Real.log_le_log (show 0 < 4 * a by positivity) hs
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) ha.ne'] at ht
    linarith
  have hy' : |y / Real.sqrt a| ≤ R := by rwa [abs_div, abs_of_pos hA, div_le_iff₀ hA]
  have hz' : |z / Real.sqrt s| ≤ R := by rwa [abs_div, abs_of_pos hS, div_le_iff₀ hS]
  have hk := hb _ hb₀ _ _ hz' hy'
  have hp : Real.exp (-ell * (Real.log s - Real.log a)) = (a / s) ^ ell := by
    rw [Real.rpow_def_of_pos (div_pos ha hs'), Real.log_div ha.ne' hs'.ne']
    congr 1
    ring
  rw [hp] at hk
  have hlo := mul_le_mul
    (div_le_div_of_nonneg_right (physicalKernel_gaussian_lower hz') hS.le) hk.1
    (mul_nonneg hc.le (Real.rpow_nonneg (div_nonneg ha.le hs'.le) _))
    (div_nonneg (heatKernel_nonneg _ _) hS.le)
  have hhi := mul_le_mul
    (div_le_div_of_nonneg_right (heatKernel_le_at_zero zero_lt_one (z / Real.sqrt s)) hS.le) hk.2
    (hk.1.trans' (mul_nonneg hc.le (Real.rpow_nonneg (div_nonneg ha.le hs'.le) _)))
    (div_nonneg (heatKernel_nonneg _ _) hS.le)
  unfold pointSourcePhysicalStationaryKernel
  constructor
  · convert hlo using 1
    ring
  · convert hhi using 1
    ring

end SBM
