import SBM.SelectionBrownianMaximal
import SBM.SelectionSignedSourceMass

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SBM.SelectionBrownianSource

open SBM.SelectionBrownianMaximal SBM.SelectionSourceBudget
open SBM.SelectionSignedSourceMass SBM.SelectionSourceTruncation

/-- Parabolic bump scaling preserves its squared spatial integral.
With the archived unit normalization this gives the Brownian
coordinate's unit spatial variance factor. -/
theorem integral_sourceBump_sq {m : ℝ} (hm : 0 < m) (x : ℝ) (w : ℝ → ℝ) :
    (∫ y, sourceBump m x w y ^ 2) = ∫ y, w y ^ 2 := by
  let a := Real.sqrt m
  have ha : 0 < a := Real.sqrt_pos.mpr hm
  have hchange : (∫ y, w ((y - x) / a) ^ 2) = a * ∫ y, w y ^ 2 := by
    calc
      _ = ∫ y, w (y / a) ^ 2 := by
        simpa only [sub_eq_neg_add] using
          (integral_add_left_eq_self (fun y : ℝ => w (y / a) ^ 2) (-x))
      _ = _ := by
        simpa only [div_eq_inv_mul, inv_inv, abs_of_pos ha, smul_eq_mul] using
          (Measure.integral_comp_mul_left (fun y : ℝ => w y ^ 2) (a⁻¹))
  have hscale : (m ^ (-(1 / 4 : ℝ))) ^ 2 * a = 1 := by
    rw [← Real.rpow_mul_natCast hm.le, show a = m ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
      ← Real.rpow_add hm]
    norm_num
  simp only [sourceBump, mul_pow, integral_const_mul]
  change (m ^ (-(1 / 4 : ℝ))) ^ 2 * (∫ y, w ((y - x) / a) ^ 2) = _
  rw [hchange, ← mul_assoc, hscale, one_mul]

/-- The actual early-stop event in the signed-source argument. The
Brownian threshold contributes `D⁻²` and the source threshold
contributes its normalized terminal second moment divided by `D²`. -/
theorem sourceStopTime_early_probability_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℝ mΩ} {C : ℝ → Ω → ℝ} {s m D K : ℝ}
    (hm : 0 < m) (hD : 0 < D)
    (hC₀ : C s =ᵐ[μ] 0)
    (hC : ∀ᵐ ω ∂μ, ContinuousOn (fun t => C t ω) (Icc s (s + m)))
    (had : ∀ t ∈ Icc s (s + m), StronglyMeasurable[ℱ t] (C t))
    (hlaw : ∀ t ∈ Icc s (s + m), ∀ u ∈ Icc s (s + m), t ≤ u →
      HasLaw (C u - C t) (gaussianReal 0 (u - t).toNNReal) μ)
    (hindep : ∀ t ∈ Icc s (s + m), ∀ u ∈ Icc s (s + m), t ≤ u →
      Indep ((borel ℝ).comap (C u - C t)) (ℱ t) μ)
    (G : Ω → ℝ → ℝ) (hG₀ : ∀ ω v, 0 ≤ G ω v)
    (hG : ∀ ω, IntervalIntegrable (G ω) volume s (s + m))
    (hJ : Integrable (fun ω => normalizedMass m s (G ω) ^ 2) μ)
    (hK : (∫ ω, normalizedMass m s (G ω) ^ 2 ∂μ) ≤ K) :
    μ.real {ω | sourceStopTime m s D (fun t => C t ω) (G ω) < s + m} ≤
      (1 + K) / D ^ 2 :=
  earlyStop_le hD (sourceStopTime_earlyStop_subset hm (fun ω t => C t ω) G hG₀ hG)
    (brownian_interval_crossing_le hm hD hC₀ hC had hlaw hindep) hJ hK

end SBM.SelectionBrownianSource
