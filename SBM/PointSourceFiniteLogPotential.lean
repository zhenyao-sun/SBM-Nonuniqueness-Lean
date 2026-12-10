import SBM.PointSourceParabolicScaling
import SBM.PointSourceProfileUniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
open scoped NNReal

namespace SBM

/-- The time-one uniform error transfers to the scale-invariant potential
at every positive time once the rescaled strength exceeds the threshold. -/
theorem exists_pointSourceProfile_scaledPotential {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∃ L : ℝ≥0, ∃ F : ℝ → ℝ,
      LipschitzWith L F ∧
      (∀ x, 0 ≤ F x ∧ F x ≤ pointSourceGaussianBarrier C d 1 x) ∧
      ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, 0 ≤ q →
        ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u →
          ∀ {r : ℝ}, 0 < r → (N : ℝ) ≤ q * Real.sqrt r →
            ∀ x, F (x / Real.sqrt r) - r * u (r, x) ∈ Icc 0 e := by
  obtain ⟨C, hC, L, F, hFL, hbar, _, hunif⟩ := exists_pointSourceProfile_uniform hd hd'
  refine ⟨C, hC, L, F, hFL, hbar, ?_⟩
  intro e he
  obtain ⟨N, hN⟩ := hunif e he
  refine ⟨N, ?_⟩
  intro q hq u hu r hr hrq x
  let a := Real.sqrt r
  have ha : 0 < a := Real.sqrt_pos.mpr hr
  obtain ⟨v, hv⟩ := exists_isPointSourceLimit (mul_nonneg hq ha.le) 0
  have hscale := hu.parabolic_scale hv hq ha zero_lt_one (x / a)
  have hsq : a ^ 2 = r := Real.sq_sqrt hr.le
  rw [mul_one, mul_div_cancel₀ _ ha.ne', hsq] at hscale
  simpa only [← hscale] using hN hrq hv (x / a)

/-- On a fixed positive time interval, the logarithm of the path-weight
ratio is bounded by the uniform rescaled potential error times the
logarithmic length of the interval. -/
theorem integral_pointSourcePathPotential_gap {F γ : ℝ → ℝ}
    (hF : Measurable F) (hγ : Measurable γ)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u)
    {v s e : ℝ} (hv : 0 < v) (hvs : v ≤ s)
    (hGap : ∀ r ∈ Icc v s, ∀ x, F (x / Real.sqrt r) - r * u (r, x) ∈ Icc 0 e) :
    let gap := fun r => F (γ r / Real.sqrt r) / r - u (r, γ r)
    IntervalIntegrable gap volume v s ∧
      (∫ r in v..s, gap r) ∈ Icc 0 (e * Real.log (s / v)) := by
  let g : ℝ → ℝ := fun r => F (γ r / Real.sqrt r) / r - u (r, γ r)
  let m : ℝ → ℝ := fun r => e * r⁻¹
  change IntervalIntegrable g volume v s ∧ (∫ r in v..s, g r) ∈ _
  have hs := hv.trans_le hvs
  have hm : IntervalIntegrable m volume v s := by
    refine ContinuousOn.intervalIntegrable ((continuousOn_const.mul
      (continuousOn_id.inv₀ ?_)) : ContinuousOn m (uIcc v s))
    intro x hx
    rw [uIcc_of_le hvs] at hx
    exact (hv.trans_le hx.1).ne'
  have hgm : Measurable g :=
    ((hF.comp (hγ.div (Real.continuous_sqrt.measurable))).div measurable_id).sub
      (hu.comp (measurable_id.prodMk hγ))
  have hp (r : ℝ) (hr : r ∈ Ioc v s) : g r ∈ Icc 0 (m r) := by
    have hr₀ := hv.trans hr.1
    have hf := hGap r ⟨hr.1.le, hr.2⟩ (γ r)
    have hg : g r = (F (γ r / Real.sqrt r) - r * u (r, γ r)) / r := by
      dsimp only [g]
      field_simp [hr₀.ne']
    rw [hg]
    exact ⟨div_nonneg hf.1 hr₀.le, by
      simpa only [m, div_eq_mul_inv] using div_le_div_of_nonneg_right hf.2 hr₀.le⟩
  have hi : IntegrableOn g (Ioc v s) := hm.1.mono' hgm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr => by
      rw [Real.norm_of_nonneg (hp r hr).1]
      exact (hp r hr).2))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hvs).mpr hi, ?_⟩
  rw [intervalIntegral.integral_of_le hvs]
  refine ⟨setIntegral_nonneg measurableSet_Ioc fun r hr => (hp r hr).1, ?_⟩
  calc
    _ ≤ ∫ r in Ioc v s, m r :=
      setIntegral_mono_on hi hm.1 measurableSet_Ioc fun r hr => (hp r hr).2
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hvs]
      simp only [m, intervalIntegral.integral_const_mul, integral_inv_of_pos hv hs]

/-- The uniform approximation applies to the entire physical interval
whenever it applies at its left endpoint. -/
theorem exists_pointSourceProfile_finiteLogPotential {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∃ L : ℝ≥0, ∃ F : ℝ → ℝ,
      LipschitzWith L F ∧
      (∀ x, 0 ≤ F x ∧ F x ≤ pointSourceGaussianBarrier C d 1 x) ∧
      ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, 0 ≤ q →
        ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u →
          ∀ {v s : ℝ}, 0 < v → v ≤ s → (N : ℝ) ≤ q * Real.sqrt v →
            ∀ {γ : ℝ → ℝ}, Measurable γ →
              let gap := fun r => F (γ r / Real.sqrt r) / r - u (r, γ r)
              IntervalIntegrable gap volume v s ∧
                (∫ r in v..s, gap r) ∈ Icc 0 (e * Real.log (s / v)) := by
  obtain ⟨C, hC, L, F, hF, hbar, hscale⟩ := exists_pointSourceProfile_scaledPotential hd hd'
  refine ⟨C, hC, L, F, hF, hbar, ?_⟩
  intro e he
  obtain ⟨N, hN⟩ := hscale e he
  refine ⟨N, ?_⟩
  intro q hq u hu v s hv hvs hqv γ hγ
  refine integral_pointSourcePathPotential_gap hF.continuous.measurable hγ hu.1 hv hvs ?_
  exact fun r hr => hN hq hu (hv.trans_le hr.1)
    (hqv.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.1) hq))

end SBM
