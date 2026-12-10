import SBM.MovingHeatTestDerivative
import SBM.WalshTestedHeat

open Filter MeasureTheory Set

namespace SBM

/-- The time-space coefficient of the moving test on the testing slab. The terminal endpoint is open, as in the
tested heat kernel. -/
noncomputable def movingHeatTestMultiplier (f : ℝ → ℝ → ℝ) (a t : ℝ) (p : SpaceTime) : ℝ :=
  ((Ico a t ∩ Ioi 0) ×ˢ (univ : Set ℝ)).indicator (fun z => f z.1 z.2) p

/-- Subtracting the two endpoint kernels for a moving heat test leaves
the local martingale multiplier and the time-integrated generator. -/
theorem testedHeatKernel_moving_identity
    {f G : ℝ → ℝ → ℝ} {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hFund : ∀ s ∈ Icc 0 t, ∀ v ∈ Icc s t, ∀ x,
      heatFlow (f v) (v - s) x = f s x + ∫ r in s..v, heatFlow (G r) (r - s) x)
    (hG : ∀ s x, Continuous (fun r => heatFlow (G r) (r - s) x)) :
    ∀ p : SpaceTime,
      testedHeatKernel (f t) t p - testedHeatKernel (f a) a p -
        movingHeatTestMultiplier f a t p =
          ∫ r in a..t, testedHeatKernel (G r.toNNReal) r.toNNReal p := by
  intro p
  have hNN (r : ℝ) (hr : a ≤ r) : (r.toNNReal : ℝ) = r :=
    Real.coe_toNNReal r (ha.trans hr)
  have hJ₀ (h : ¬p.1 ∈ Ico a t) : movingHeatTestMultiplier f a t p = 0 :=
    indicator_of_notMem (fun hp => h hp.1.1) _
  by_cases hp₀ : 0 < p.1
  · rcases lt_or_ge p.1 a with hpA | hpA
    · have hFundA := hFund p.1 ⟨hp₀.le, hpA.le.trans hat⟩
      have hpT := hpA.trans_le hat
      rw [testedHeatKernel, if_pos ⟨hp₀, hpT⟩, testedHeatKernel, if_pos ⟨hp₀, hpA⟩,
        hJ₀ (fun h => hpA.not_ge h.1), sub_zero]
      have hMove : (∫ r in a..t, testedHeatKernel (G r.toNNReal) r.toNNReal p) =
          ∫ r in a..t, heatFlow (G r) (r - p.1) p.2 := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hat] at hr
        change testedHeatKernel (G r.toNNReal) r.toNNReal p = heatFlow (G r) (r - p.1) p.2
        rw [hNN r hr.1, testedHeatKernel, if_pos ⟨hp₀, hpA.trans_le hr.1⟩]
      rw [hMove]
      rw [hFundA t ⟨hpT.le, le_rfl⟩, hFundA a ⟨hpA.le, hat⟩,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((hG _ _).intervalIntegrable p.1 a) ((hG _ _).intervalIntegrable a t)]
      ring
    · rcases lt_or_ge p.1 t with hpT | hpT
      · have hpH : p.1 ∈ Icc 0 t := ⟨hp₀.le, hpT.le⟩
        have he := hFund p.1 hpH t ⟨hpT.le, le_rfl⟩ p.2
        have hInt (r : ℝ) (hr : r ∈ Ioc a t) :
            testedHeatKernel (G r.toNNReal) r.toNNReal p =
              (Ioi p.1).indicator (fun r => heatFlow (G r) (r - p.1) p.2) r := by
          rw [hNN r hr.1.le]
          by_cases hpr : p.1 < r
          · rw [testedHeatKernel, if_pos ⟨hp₀, hpr⟩, indicator_of_mem (show r ∈ Ioi p.1 from hpr)]
          · rw [testedHeatKernel, if_neg (fun h => hpr h.2), indicator_of_notMem (show r ∉ Ioi p.1 from hpr)]
        have hEq : (∫ r in a..t, testedHeatKernel (G r.toNNReal) r.toNNReal p) =
            ∫ r in p.1..t, heatFlow (G r) (r - p.1) p.2 := by
          rw [intervalIntegral.integral_of_le hat, intervalIntegral.integral_of_le hpT.le]
          calc
            _ = ∫ r in Ioc a t, (Ioi p.1).indicator (fun r => heatFlow (G r) (r - p.1) p.2) r :=
              integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono hInt)
            _ = _ := by
              rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
              have he : Ioi p.1 ∩ Ioc a t = Ioc p.1 t := by
                ext r
                change (p.1 < r ∧ a < r ∧ r ≤ t) ↔ (p.1 < r ∧ r ≤ t)
                exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hpA.trans_lt h.1, h.2⟩⟩
              rw [he]
        rw [hEq, testedHeatKernel, if_pos ⟨hp₀, hpT⟩, testedHeatKernel,
          if_neg (fun h => hpA.not_gt h.2), sub_zero, he]
        rw [movingHeatTestMultiplier,
          indicator_of_mem (show p ∈ (Ico a t ∩ Ioi 0) ×ˢ (univ : Set ℝ) from ⟨⟨⟨hpA, hpT⟩, hp₀⟩, mem_univ _⟩)]
        ring
      · rw [testedHeatKernel, if_neg (fun h => hpT.not_gt h.2),
          testedHeatKernel, if_neg (fun h => (hat.trans hpT).not_gt h.2),
          hJ₀ (fun h => hpT.not_gt h.2)]
        apply Eq.symm
        rw [show (0 : ℝ) - 0 - 0 = 0 from by norm_num]
        refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
        intro r hr
        rw [uIcc_of_le hat] at hr
        change testedHeatKernel (G r.toNNReal) r.toNNReal p = 0
        rw [hNN r hr.1, testedHeatKernel, if_neg (fun h => (hr.2.trans hpT).not_gt h.2)]
  · have hj : movingHeatTestMultiplier f a t p = 0 :=
      indicator_of_notMem (fun hp => hp₀ hp.1.2) _
    simp [testedHeatKernel, hp₀, hj]

end SBM
