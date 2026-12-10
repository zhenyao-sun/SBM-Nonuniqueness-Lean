import SBM.TestedDriftConvolution
import SBM.HeatKernelEstimates

open MeasureTheory Set Filter

namespace SBM

open private testedDriftConvolution_integrable_eq_kernel from SBM.TestedDriftConvolution

/-- A source which vanishes after the cut evolves by free heat from
its Duhamel contribution at the cut. This holds for an integrable source,
including a source with unbounded values. -/
theorem heatFlow_frozen_driftConvolution {Ω : Type} (b : Field Ω) (ω : Ω)
    {s t : ℝ} (hst : s < t) (x : ℝ)
    (hb : Measurable (fun p : SpaceTime => b ω p.1 p.2))
    (hbi : Integrable (fun p : SpaceTime => b ω p.1 p.2) intensity)
    (hCut : ∀ᵐ p ∂intensity, s ≤ p.1 → b ω p.1 p.2 = 0) :
    heatFlow (driftConvolution b ω s) (t - s) x = driftConvolution b ω t x := by
  let φ (y : ℝ) := heatKernel (t - s) (x - y)
  have hl := sub_pos.mpr hst
  have hφ : Measurable φ := (continuous_heatKernel hl).measurable.comp (measurable_const.sub measurable_id)
  have hφB (y : ℝ) : |φ y| ≤ heatKernel (t - s) 0 := by
    rw [abs_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero hl _
  rw [heatFlow, if_pos hl]
  change (∫ y, φ y * (∫ p, convolutionKernel s y p * b ω p.1 p.2 ∂intensity)) = _
  rw [(testedDriftConvolution_integrable_eq_kernel hφ hφB s hb hbi).2]
  apply integral_congr_ae
  filter_upwards [hCut] with p hp
  by_cases h : 0 < p.1 ∧ p.1 < s
  · have h' : 0 < p.1 ∧ p.1 < t := ⟨h.1, h.2.trans hst⟩
    simp only [testedHeatKernel, convolutionKernel, if_pos h, if_pos h']
    rw [heatFlow, if_pos (sub_pos.mpr h.2)]
    have hEq :
        (∫ y, heatKernel (s - p.1) (p.2 - y) * φ y) = heatKernel (t - p.1) (x - p.2) := by
      calc
        _ = ∫ y, heatKernel (t - s) (x - y) * heatKernel (s - p.1) (y - p.2) := by
          apply integral_congr_ae
          exact ae_of_all _ fun y => by
            change heatKernel (s - p.1) (p.2 - y) * heatKernel (t - s) (x - y) =
              heatKernel (t - s) (x - y) * heatKernel (s - p.1) (y - p.2)
            rw [show p.2 - y = -(y - p.2) by ring, heatKernel_neg, mul_comm]
        _ = _ := by
          rw [integral_heatKernel_mul_heatKernel hl (sub_pos.mpr h.2),
            show t - s + (s - p.1) = t - p.1 by ring]
    rw [hEq]
  · by_cases h' : 0 < p.1 ∧ p.1 < t
    · have hp' : s ≤ p.1 := le_of_not_gt fun hps => h ⟨h'.1, hps⟩
      simp [hp hp']
    · simp [testedHeatKernel, convolutionKernel, h, h']

end SBM
