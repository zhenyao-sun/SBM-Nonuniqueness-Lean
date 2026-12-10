import SBM.TemperedBackwardAbsorption
import SBM.BackwardAbsorptionEnvelope

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace SBM

/-- A signed moving spatial test with its backward heat restart.
The drift is the source term in the paired field equation. -/
structure SignedBackwardHeatTest (G D : ℝ × ℝ → ℝ) (T CG CD : ℝ) : Prop where
  test_continuous : ContinuousOn G (Icc 0 T ×ˢ (univ : Set ℝ))
  drift_continuous : ContinuousOn D (Icc 0 T ×ˢ (univ : Set ℝ))
  test_bound : ∀ s ∈ Icc 0 T, ∀ x, |G (s, x)| ≤ CG * Real.exp (-|x|)
  drift_bound : ∀ s ∈ Icc 0 T, ∀ x, |D (s, x)| ≤ CD * Real.exp (-|x|)
  restart : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → ∀ x,
    heatFlow (fun y => G (b, y)) (b - a) x - G (a, x) =
      ∫ s in a..b, heatFlow (fun y => D (s, y)) (s - a) x

theorem continuous_timeClampedTest {G : ℝ × ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hG : ContinuousOn G (Icc 0 T ×ˢ (univ : Set ℝ))) :
    Continuous (fun p : ℝ × ℝ => G (clampTime T p.1, p.2)) :=
  hG.comp_continuous (((continuous_clampTime T).comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨clampTime_mem_Icc hT p.1, mem_univ _⟩)

theorem SignedBackwardHeatTest.testedHeatKernel_restart
    {G D : ℝ × ℝ → ℝ} {T CG CD : ℝ} (h : SignedBackwardHeatTest G D T CG CD)
    {t : ℝ} (ht : t ∈ Icc 0 T) (z : SpaceTime) :
    testedHeatKernel (fun x => G (t, x)) t z - testedHeatKernel (fun x => G (0, x)) 0 z -
      (if 0 < z.1 ∧ z.1 < t then G (z.1, z.2) else 0) =
      ∫ s in 0..t, testedHeatKernel (fun x => D (clampTime T s.toNNReal, x)) s.toNNReal z := by
  have hz₀ : ¬ (0 < z.1 ∧ z.1 < (0 : ℝ)) := fun h => (not_lt_of_ge h.1.le) h.2
  by_cases hz : 0 < z.1 ∧ z.1 < t
  · have hRestart := h.restart z.1 ⟨hz.1.le, hz.2.le.trans ht.2⟩ t ht hz.2.le z.2
    simp only [testedHeatKernel, if_pos hz, if_neg hz₀, sub_zero]
    rw [hRestart, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hz.2.le]
    let H (s : ℝ) := heatFlow (fun y => D (s, y)) (s - z.1) z.2
    have he :
        (∫ s in Ioc (0 : ℝ) t,
          if 0 < z.1 ∧ z.1 < (s.toNNReal : ℝ) then
            heatFlow (fun x => D (clampTime T s.toNNReal, x)) ((s.toNNReal : ℝ) - z.1) z.2
          else 0) = ∫ s in Ioc (0 : ℝ) t, (Ioi z.1).indicator H s := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with s hs
      rw [Real.coe_toNNReal s hs.1.le]
      by_cases hsz : z.1 < s
      · rw [if_pos ⟨hz.1, hsz⟩, indicator_of_mem (show s ∈ Ioi z.1 from hsz)]
        rw [clampTime_eq_self (show s ∈ Icc 0 T from ⟨hs.1.le, hs.2.trans ht.2⟩)]
      · rw [if_neg (fun h => hsz h.2), indicator_of_notMem (show s ∉ Ioi z.1 from hsz)]
    have hSet : Ioc (0 : ℝ) t ∩ Ioi z.1 = Ioc z.1 t := by
      ext s
      exact ⟨fun hs => ⟨hs.2, hs.1.2⟩, fun hs => ⟨⟨hz.1.trans hs.1, hs.2⟩, hs.1⟩⟩
    rw [he, setIntegral_indicator measurableSet_Ioi, hSet]
  · rw [if_neg hz]
    have hZ (s : ℝ) (hs : s ∈ Icc 0 t) :
        testedHeatKernel (fun x => D (clampTime T s.toNNReal, x)) s.toNNReal z = 0 := by
      have he : ¬ (0 < z.1 ∧ z.1 < (s.toNNReal : ℝ)) := by
        rw [Real.coe_toNNReal _ hs.1]
        exact fun h' => hz ⟨h'.1, h'.2.trans_le hs.2⟩
      simp only [testedHeatKernel, if_neg he]
    rw [show (∫ s in 0..t, testedHeatKernel (fun x => D (clampTime T s.toNNReal, x))
        s.toNNReal z) = 0 from by
      rw [intervalIntegral.integral_of_le ht.1]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => hZ s (Ioc_subset_Icc_self hs)]
    simp [testedHeatKernel, hz, hz₀]

end SBM
