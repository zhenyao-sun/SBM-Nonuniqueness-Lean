import SBM.RegularizedStoppedTiltReplay

open MeasureTheory Set Filter
open SBM.SelectionSignedSourceMass

namespace SBM

/-- For the archived sign and scale, clipping is inactive through a
self-consistent source stop. -/
theorem clippedTiltDrift_eq_of_sourceStop {m s D e : ℝ} (hm : 0 < m)
    (hD : 0 < D) (he : |e| = 1) {C G : ℝ → ℝ}
    (hC : ContinuousOn C (Icc s (s + m))) (hC₀ : C s = 0)
    (hG : IntervalIntegrable G volume s (s + m)) {t : ℝ}
    (ht : t ∈ Icc s (sourceStopTime m s D C G)) :
    clippedTiltDrift (e * tilt D / Real.sqrt m) (C t) =
      (e * tilt D / Real.sqrt m) / denominator e (tilt D) (Real.sqrt m) (C t) := by
  have hc := (sourceStopTime_caps hm hD hC hC₀ hG t ht).1
  have hb := (denominator_bounds he hD (Real.sqrt_pos.mpr hm) hc).1
  have heq : 1 + e * tilt D / Real.sqrt m * C t =
      denominator e (tilt D) (Real.sqrt m) (C t) := by
    unfold denominator
    ring
  rw [clippedTiltDrift, heq, max_eq_right hb]

/-- The actual spatial source of a local stopped replay has sign e
and absolute integrated mass at most m. -/
theorem regularized_replay_source_variation {m s D e η : ℝ}
    (hm : 0 < m) (hD : 0 < D) (he : |e| = 1)
    {w C : ℝ → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hC : ContinuousOn C (Icc s (s + m))) (hC₀ : C s = 0)
    (u : ℝ → ℝ → ℝ) :
    let G := fun t => ∫ y, w y * regularizedCoeff η (u t y)
    let τ := sourceStopTime m s D C G
    let b := stopControl (fun (_ : Unit) => τ)
      (clippedTiltControl s (s + m) (e * tilt D / Real.sqrt m) (fun t _ => C t) w)
    let S := regularizedDriftSource η b (fun (_ : Unit) => u) ()
    IntervalIntegrable G volume s (s + m) →
    (∀ t ∈ Ioc s (s + m), ∀ y, 0 ≤ e * S t y) ∧
      (∫ t in s..s + m, ∫ y, |S t y|) ≤ m := by
  intro G τ b S hG
  have hs : s ≤ s + m := le_add_of_nonneg_right hm.le
  have hwt (t y : ℝ) : 0 ≤ w y * regularizedCoeff η (u t y) :=
    mul_nonneg (hw y) (regularizedCoeff_nonneg _ _)
  have hpoint (t : ℝ) (ht : t ∈ Ioc s (s + m)) (y : ℝ) :
      S t y = stoppedSource e (tilt D) (Real.sqrt m) (C t) t τ
        (w y * regularizedCoeff η (u t y)) := by
    by_cases h : t ≤ τ
    · simp only [S, regularizedDriftSource, b, stopControl, if_pos h, clippedTiltControl,
        if_pos ht, stoppedSource]
      rw [clippedTiltDrift_eq_of_sourceStop hm hD he hC hC₀ hG ⟨ht.1.le, h⟩]
      ring
    · simp [S, regularizedDriftSource, b, stopControl, stoppedSource, h]
  constructor
  · intro t ht y
    rw [hpoint t ht y]
    by_cases h : t ≤ τ
    · have hcap := sourceStopTime_caps hm hD hC hC₀ hG t ⟨ht.1.le, h⟩
      have hden := (denominator_bounds he hD (Real.sqrt_pos.mpr hm) hcap.1).1
      simp only [stoppedSource, if_pos h]
      rw [show e * (e * (tilt D / Real.sqrt m) * (w y * regularizedCoeff η (u t y)) /
          denominator e (tilt D) (Real.sqrt m) (C t)) =
        (e ^ 2 * (tilt D / Real.sqrt m) * (w y * regularizedCoeff η (u t y))) /
          denominator e (tilt D) (Real.sqrt m) (C t) by ring]
      have htilt : 0 ≤ tilt D / Real.sqrt m := by unfold tilt; positivity
      exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) htilt) (hwt t y)) (by linarith)
    · simp [stoppedSource, h]
  · have hCm := (hC.mono (fun _ ht => ⟨ht.1.le, ht.2⟩ : Ioc s (s + m) ⊆ Icc s (s + m))).aestronglyMeasurable
      (μ := volume) measurableSet_Ioc
    have hGm : AEStronglyMeasurable G (volume.restrict (Ioc s (s + m))) := hG.1.aestronglyMeasurable
    have hDen : AEMeasurable (fun t => denominator e (tilt D) (Real.sqrt m) (C t))
        (volume.restrict (Ioc s (s + m))) :=
      aemeasurable_const.add ((hCm.aemeasurable.const_mul _).div_const _)
    have hsrc : AEStronglyMeasurable
        (fun t => stoppedSource e (tilt D) (Real.sqrt m) (C t) t τ (G t))
        (volume.restrict (Ioc s (s + m))) := by
      have hratio := ((hGm.aemeasurable.const_mul (e * (tilt D / Real.sqrt m))).div hDen)
      exact hratio.aestronglyMeasurable.indicator measurableSet_Iic
    refine le_trans ?_ (sourceStopTime_variation_le hm hD he hC hC₀ hG
      (fun t => integral_nonneg (hwt t)) hsrc)
    rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    simp_rw [hpoint t ht]
    exact integral_abs_stoppedSource_space e (tilt D) (Real.sqrt m) (C t) t τ (hwt t)

end SBM
