import SBM.SelectionTiltedMassBound
import SBM.FrozenWalshCombination

open MeasureTheory Set

namespace SBM

/-- The source budget and the integrable stopped drift give a uniform
mass estimate in the original absolute time coordinate. -/
theorem response_stopped_mass_mean_le {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {a T m κ c B : ℝ}
    (haT : a ≤ T) (hm : 0 < m) (horizon : m + (T - a) ≤ 1)
    (hκ : κ < 1) (hc : 0 < c)
    {H : ℝ → Ω → ℝ} {G : ℝ → ℝ}
    (hH : ∀ r ∈ Icc a T, Integrable (H r) Q)
    (hH₀ : ∀ r ∈ Icc a T, 0 ≤ᵐ[Q] H r)
    (hG : IntegrableOn G (Ioc a T))
    (hbound : ∀ r ∈ Ioc a T,
      G r ≤ (Real.sqrt (2 / c) * (m + (r - a)) ^ (-(1 + κ) / 2)) *
        (∫ ω, Real.sqrt (H r ω) ∂Q))
    (hbalance : ∀ t ∈ Icc a T, (∫ ω, H t ω ∂Q) ≤ B + ∫ r in Ioc a t, G r) :
    ∀ t ∈ Icc a T, (∫ ω, H t ω ∂Q) ≤
      2 * B + (2 * Real.sqrt (2 / c) / (1 - κ)) ^ 2 := by
  have ha (v : ℝ) (hv : v ∈ Icc 0 (T - a)) : a + v ∈ Icc a T :=
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hGi : IntegrableOn (fun r => G (a + r)) (Ioc 0 (T - a)) := by
    have hPre : (fun r => a + r) ⁻¹' Ioc a T = Ioc 0 (T - a) := by
      ext r
      simp only [mem_preimage, mem_Ioc]
      constructor <;> exact fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
    have he : MeasurableEmbedding (fun r : ℝ => a + r) :=
      (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
    have hp := (measurePreserving_add_left volume a).restrict_preimage_emb he (Ioc a T)
    rw [hPre] at hp
    exact hp.integrable_comp_of_integrable hG
  have hR (v : ℝ) (hv : v ∈ Icc 0 (T - a)) :
      (∫ ω, H (a + v) ω ∂Q) ≤ B + ∫ r in Ioc a T, |G r| := by
    refine (hbalance _ (ha v hv)).trans (add_le_add_left ?_ _)
    have hGv := hG.mono_set (Ioc_subset_Ioc_right (ha v hv).2)
    exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans
      (setIntegral_mono_set hG.abs (ae_of_all _ fun _ => abs_nonneg _)
        (Ioc_subset_Ioc_right (ha v hv).2).eventuallyLE))
  have h := SelectionTiltedMassBound.localized_mass_le hm (sub_nonneg.mpr haT) horizon hκ hc
    (D := fun v => H (a + v)) (G := fun v => G (a + v))
    (fun v hv => hH _ (ha v hv)) (fun v hv => hH₀ _ (ha v hv)) hR hGi
    (fun v hv => by
      have he := hbound (a + v) ⟨by linarith [hv.1], (ha v ⟨hv.1.le, hv.2⟩).2⟩
      rwa [add_sub_cancel_left] at he)
    (fun v hv => by
      rw [frozen_shift_test_primitive hv.1, intervalIntegral.integral_of_le (ha v hv).1]
      exact hbalance _ (ha v hv))
  intro t ht
  have he := h (t - a) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  simpa only [add_sub_cancel] using he

end SBM
