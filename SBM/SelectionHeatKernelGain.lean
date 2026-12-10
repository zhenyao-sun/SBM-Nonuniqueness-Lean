import SBM.SelectionWalshKernelStability
import SBM.ConvolutionEnergy

open MeasureTheory Set

namespace SBM.SelectionHeatKernelGain

open SBM SBM.SelectionWalshKernelStability

/-- The explicit delayed heat-kernel mass gives the recent-strip bound
required by the general weighted Walsh stability theorem. -/
theorem convolutionKernel_recent_energy_le {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (x : ℝ) :
    (∫ z in {z : SpaceTime | t - r < z.1}, convolutionKernel t x z ^ 2 ∂intensity) ≤
      Real.sqrt r / Real.sqrt Real.pi := by
  let s := max 0 (t - r)
  have hs : 0 ≤ s := le_max_left _ _
  have hst : s ≤ t := max_le ht (sub_le_self _ hr)
  have he :
      (∫ z in {z : SpaceTime | t - r < z.1}, convolutionKernel t x z ^ 2 ∂intensity) =
        ∫ z, delayedConvolutionKernel s t x z ^ 2 ∂intensity := by
    rw [← integral_indicator (measurableSet_lt measurable_const measurable_fst)]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    by_cases hz : 0 < z.1 ∧ z.1 < t
    · by_cases hnear : t - r < z.1 <;>
        simp [Set.indicator, delayedConvolutionKernel, convolutionKernel, s, hz, hnear]
    · by_cases hnear : t - r < z.1 <;>
        simp [Set.indicator, delayedConvolutionKernel, convolutionKernel, s, hz, hnear]
  rw [he, integral_sq_delayedConvolutionKernel hs hst]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by dsimp [s]; linarith [le_max_right 0 (t - r)]))
    (Real.sqrt_nonneg _)

/-- On a bounded horizon, the actual heat rows admit any strictly positive
Volterra gain with one time weight uniform in both evaluation coordinates. -/
theorem exists_heat_weightedRow_gain {T q : ℝ} (hq : 0 < q) :
    ∃ a ≥ 0, ∀ (t : Icc (0 : ℝ) T) x,
      Integrable (weightedRow a t (convolutionKernel t x)) intensity ∧
      (∫ z, weightedRow a t (convolutionKernel t x) z ∂intensity) ≤ q := by
  let J := Icc (0 : ℝ) T × ℝ
  have hd := exists_weightedRow_gain (fun j : J => (j.1 : ℝ))
    (fun j => convolutionKernel j.1 j.2) (B := Real.sqrt T / Real.sqrt Real.pi)
    (fun j => measurable_convolutionKernel j.1 j.2)
    (fun j => integrable_sq_convolutionKernel j.1.property.1 j.2)
    (fun j z hz => by
      have hn : ¬(0 < z.1 ∧ z.1 < (j.1 : ℝ)) := fun h => (not_lt_of_ge hz.le) h.2
      simp [convolutionKernel, hn])
    (fun j => by
      rw [integral_sq_convolutionKernel j.1.property.1]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt j.1.property.2) (Real.sqrt_nonneg _))
    (fun ε hε => by
      have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      let r := (ε * Real.sqrt Real.pi) ^ 2
      refine ⟨r, by dsimp [r]; positivity, fun j => ?_⟩
      refine (convolutionKernel_recent_energy_le j.1.property.1 (sq_nonneg _) j.2).trans_eq ?_
      dsimp only [r]
      rw [Real.sqrt_sq (mul_nonneg hε.le hp.le), mul_div_cancel_right₀ _ hp.ne'])
    hq
  obtain ⟨a, ha, h⟩ := hd
  exact ⟨a, ha, fun t x => h (t, x)⟩

end SBM.SelectionHeatKernelGain
