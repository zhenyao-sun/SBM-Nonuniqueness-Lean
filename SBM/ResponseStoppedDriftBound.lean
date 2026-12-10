import SBM.ResponseSpatialRateBound
import SBM.ResponseStoppedMassBound

open MeasureTheory Set

namespace SBM

/-- Normalize each active gap before taking expectation. This keeps the
square root inside the expectation of the stopped comparison mass. -/
theorem response_stopped_rate_mean_le {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q]
    {R H : Ω → ℝ} {D Z j σ : Ω → ℝ → ℝ} {M : Ω → ℝ}
    {A : Set Ω} [DecidablePred (· ∈ A)] {c h κ : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hR : AEStronglyMeasurable R Q) (hH : Integrable H Q) (hH₀ : 0 ≤ᵐ[Q] H)
    (hData : ∀ᵐ ω ∂Q, if ω ∈ A then
        Integrable (D ω) ∧ Integrable (Z ω) ∧
        (∀ᵐ x ∂volume, 0 ≤ D ω x) ∧ (∀ᵐ x ∂volume, 0 ≤ Z ω x) ∧
        (∫ x, Z ω x) = M ω ∧ c * h ^ (1 + κ) ≤ M ω ∧
        (∀ᵐ x ∂volume, j ω x ^ 2 ≤ Z ω x) ∧ (∀ᵐ x ∂volume, σ ω x ^ 2 ≤ 2 * D ω x) ∧
        AEStronglyMeasurable (fun x => j ω x * σ ω x) volume ∧
        R ω = (∫ x, j ω x * σ ω x) / M ω ∧ H ω = ∫ x, D ω x
      else R ω = 0) :
    Integrable R Q ∧ (∫ ω, R ω ∂Q) ≤
      (Real.sqrt (2 / c) * h ^ (-(1 + κ) / 2)) * ∫ ω, Real.sqrt (H ω) ∂Q := by
  classical
  let K := Real.sqrt (2 / c) * h ^ (-(1 + κ) / 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hS : Integrable (fun ω => Real.sqrt (H ω)) Q := by
    apply (hH.add (integrable_const 1)).mono'
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable hH.aestronglyMeasurable
    · filter_upwards [hH₀] with ω hw
      change ‖Real.sqrt (H ω)‖ ≤ H ω + 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [Real.sq_sqrt hw, sq_nonneg (Real.sqrt (H ω) - 1)]
  have hb : ∀ᵐ ω ∂Q, ‖R ω‖ ≤ K * Real.sqrt (H ω) := by
    filter_upwards [hData] with ω hw
    by_cases hA : ω ∈ A
    · rw [if_pos hA] at hw
      obtain ⟨hD, hZ, hD₀, hZ₀, hM, hqM, hj, hσ, hjs, hRw, hHw⟩ := hw
      rw [Real.norm_eq_abs, hRw, hHw]
      dsimp only [K]
      rw [← response_floor_weight (κ := κ) hc hh]
      exact abs_spatial_response_rate_le hD hZ hD₀ hZ₀ hM (by positivity) hqM hj hσ hjs
    · rw [if_neg hA] at hw
      rw [hw, norm_zero]
      exact mul_nonneg hK (Real.sqrt_nonneg _)
  have hKS := hS.const_mul K
  have hi := hKS.mono' hR hb
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  apply integral_mono_ae hi hKS
  filter_upwards [hb] with ω hw
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hw)

end SBM
