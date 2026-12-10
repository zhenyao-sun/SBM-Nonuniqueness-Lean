import SBM.RegularizedTiltPair
import SBM.RegularizedAgreementThroughStop
import SBM.StoppedOccupationAgreement
import SBM.SourceStopAgreement

open MeasureTheory ProbabilityTheory Filter Set
open SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 800000 in
/-- Stopped replay driven by a supplied continuous adapted bump coordinate.
The final field and coordinate reproduce the same source stop. -/
theorem WhiteNoise.exists_regularized_stoppedTiltReplay_withCoordinate (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) {s m : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (D a : ℝ)
    (d : BoundedPredictableField F) {w : ℝ → ℝ} (hw : Measurable w)
    (hwi : Integrable w) {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ y, |w y| ≤ R)
    (B : ℝ → Ω → ℝ) (hBm : ∀ t ≥ 0, Measurable[F.filtration t] (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω)) :
    ∃ (C C' : ℝ → Ω → ℝ) (u v : Field Ω) (G H : Ω → ℝ → ℝ) (τ : Ω → ℝ),
      IsStoppingTime F.filtration τ ∧
      (∀ ω, τ ω ∈ Icc s (s + m)) ∧
      (∀ ω, ContinuousOn (fun t => C' t ω) (Icc s (s + m))) ∧
      (∀ ω, IntervalIntegrable (H ω) volume s (s + m)) ∧
      Measurable[F.predictable] (fun z : Ω × SpaceTime =>
        stopControl τ (clippedTiltControl s (s + m) a C' w) z.1 z.2.1 z.2.2) ∧
      (∀ ω t, t ∈ Icc s (τ ω) →
        C' t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C' r ω)) ∧
      (∀ ω t, t ∈ Icc s (s + m) →
        C' t ω = B t ω + ∫ r in s..min t (τ ω), clippedTiltDrift a (C r ω)) ∧
      (∀ ω t, t ∈ Icc s (τ ω) → C' t ω = C t ω) ∧
      (∀ ω, τ ω = sourceStopTime m s D (fun t => C t ω) (G ω)) ∧
      (∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C' t ω) (H ω)) ∧
      (∀ᵐ ω ∂P, ∀ r, H ω r = ∫ y, w y * regularizedCoeff η (v ω r y)) ∧
      Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → v ω t x = d.val ω t x) ∧
      (∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T →
        Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      (∀ t > 0, t ≤ s + m → ∀ x, ∀ᵐ ω ∂P, t ≤ τ ω → u ω t x = v ω t x) ∧
      ∀ t > 0, ∀ x, ControlledMildAt W η d
        (stopControl τ (clippedTiltControl s (s + m) a C' w)) v t x := by
  have hsT : s ≤ s + m := le_add_of_nonneg_right hm.le
  obtain ⟨C, hCc, hCm, hCe⟩ :=
    exists_adapted_clippedTiltCoordinate F.filtration hsT B (fun ω => (hBc ω).continuousOn)
      (fun t ht => hBm t (hs.trans ht.1)) a
  let b := clippedTiltControl s (s + m) a C w
  have hbm : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) :=
    F.predictable_continuousControl hs (fun t ω => clippedTiltDrift a (C t ω)) w
      (fun t ht => (lipschitz_clippedTiltDrift a).continuous.measurable.comp (hCm t ht))
      (fun ω => (lipschitz_clippedTiltDrift a).continuous.comp_continuousOn (hCc ω)) hw
  have hlim : 0 ≤ (2 * |a|) * R := by positivity
  have hba := abs_clippedTiltControl_le (s := s) (T := s + m) (a := a) C hR hbound
  obtain ⟨u, hu, _, hUs, hUm⟩ := W.exists_global_controlled_regularized hη d b hbm hlim hba
  obtain ⟨Mu, _, hU⟩ := hUs (s + m)
  obtain ⟨G, hG, hGm, hGi⟩ := F.exists_occupationRate hs hsT u hu hU hη hw hwi
  let τ (ω : Ω) := sourceStopTime m s D (fun t => C t ω) (G ω)
  have hτ : IsStoppingTime F.filtration τ := isStoppingTime_sourceStopTime F.filtration hm
    hCm hCc hGm hGi
  have hτs (ω : Ω) : τ ω ∈ Icc s (s + m) :=
    (clampedFirstHit_spec hsT (fun _ hr => hr.1)).1
  have hτ₀ (ω : Ω) : 0 ≤ τ ω := hs.trans (hτs ω).1
  obtain ⟨v, hv, hv₀, hVs, hVm⟩ :=
    W.exists_global_stopped_controlled_regularized hη d hτ hτ₀ b hbm hlim hba
  obtain ⟨Mv, _, hV⟩ := hVs (s + m)
  obtain ⟨H, hH, _, hHi⟩ := F.exists_occupationRate hs hsT v hv hV hη hw hwi
  have hAgree := W.regularized_ae_agrees_throughStoppingTime hτ hτ₀ hη d b (stopControl τ b)
    u v (fun ω r y hr => by simp [stopControl, hr])
    (F.predictable_stopControl hτ hτ₀ b hbm) hlim
    (fun ω r y => by
      by_cases hr : r ≤ τ ω
      · simpa only [stopControl, if_pos hr] using hba ω r y
      · simpa only [stopControl, if_neg hr, abs_zero] using hlim)
    hu hv (hs.trans hsT) hU hV (fun t ht _ x => hUm t ht x) (fun t ht _ x => hVm t ht x)
  have hPrim := F.occupationPrimitive_ae_eq_throughStoppingTime hτ hτ₀ hs
    (fun ω => (hτs ω).2) hu hv hAgree η w hG hH
  let C' (t : ℝ) (ω : Ω) := B t ω + ∫ r in s..min t (τ ω), clippedTiltDrift a (C r ω)
  have hCeq (ω : Ω) (t : ℝ) (ht : t ∈ Icc s (τ ω)) : C' t ω = C t ω := by
    change B t ω + (∫ r in s..min t (τ ω), clippedTiltDrift a (C r ω)) = C t ω
    rw [min_eq_left ht.2]
    exact (hCe ω t ⟨ht.1, ht.2.trans (hτs ω).2⟩).symm
  have hτ' : ∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C' t ω) (H ω) := by
    filter_upwards [hPrim] with ω hω
    exact (sourceStopTime_congr_through hm (hCc ω) (hGi ω)
      (fun t ht => ⟨(hCeq ω t ht).symm, hω t ht⟩)).symm
  have hcontrol : stopControl τ b = stopControl τ (clippedTiltControl s (s + m) a C' w) := by
    funext ω t y
    by_cases ht : t ≤ τ ω
    · by_cases hst : t ∈ Ioc s (s + m)
      · simp only [stopControl, if_pos ht, b, clippedTiltControl, if_pos hst,
          hCeq ω t ⟨hst.1.le, ht⟩]
      · simp [stopControl, ht, b, clippedTiltControl, hst]
    · simp [stopControl, ht]
  have hC'c (ω : Ω) : ContinuousOn (fun t => C' t ω) (Icc s (s + m)) := by
    let D (r : ℝ) := clippedTiltDrift a (C r ω)
    have hd : ContinuousOn D (Icc s (s + m)) :=
      (lipschitz_clippedTiltDrift a).continuous.comp_continuousOn (hCc ω)
    have hi : IntervalIntegrable D volume s (s + m) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hsT]
      exact hd
    have hprim : ContinuousOn (fun t => ∫ r in s..t, D r) (Icc s (s + m)) := by
      rw [← uIcc_of_le hsT]
      exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    exact (hBc ω).continuousOn.add
      (hprim.comp (continuous_id.min continuous_const).continuousOn
        (fun _ ht => ⟨le_min ht.1 (hτs ω).1, (min_le_left _ _).trans ht.2⟩))
  have hC'e (ω : Ω) (t : ℝ) (ht : t ∈ Icc s (τ ω)) :
      C' t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (C' r ω) := by
    rw [hCeq ω t ht, hCe ω t ⟨ht.1, ht.2.trans (hτs ω).2⟩]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun r hr => congrArg (clippedTiltDrift a) (hCeq ω r ⟨hr.1, hr.2.trans ht.2⟩).symm
  have hcontrolm : Measurable[F.predictable] (fun z : Ω × SpaceTime =>
      stopControl τ (clippedTiltControl s (s + m) a C' w) z.1 z.2.1 z.2.2) := by
    rw [← hcontrol]
    exact F.predictable_stopControl hτ hτ₀ b hbm
  exact ⟨C, C', u, v, G, H, τ, hτ, hτs, hC'c, hHi, hcontrolm, hC'e,
    fun _ _ _ => rfl, hCeq, fun _ => rfl, hτ', hH, hv, hv₀, hVs, hAgree,
    fun t ht x => hcontrol ▸ hVm t ht x⟩

set_option maxHeartbeats 800000 in
/-- A single local clipped replay and its stopped version, constructed on
the same noise. The final field determines the same stop when the
coordinate uses the stopped feedback and the rate uses the final field. -/
theorem WhiteNoise.exists_regularized_stoppedTiltReplay (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) {s m : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (D a : ℝ)
    (d : BoundedPredictableField F) {w : ℝ → ℝ} (hw : Measurable w)
    (hL : MemLp w 2 volume) (hwi : Integrable w) (hunit : (∫ y, w y ^ 2) = 1)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ y, |w y| ≤ R) :
    ∃ (B C C' : ℝ → Ω → ℝ) (u v : Field Ω) (G H : Ω → ℝ → ℝ) (τ : Ω → ℝ),
      (∀ t ≥ 0, Measurable[F.filtration t] (B t)) ∧
      (∀ ω, Continuous (fun t => B t ω)) ∧ B s =ᵐ[P] 0 ∧
      (∀ r (hr : r ∈ Icc s (s + m)), ∀ t ∈ Icc s (s + m), ∀ hrt : r ≤ t,
        (B t - B r) =ᵐ[P] (W.walshIntegral.integral
          (PredictableL2.ofSpatialWeight (hs.trans hr.1) hrt hw hL) : Ω → ℝ) ∧
        HasLaw (B t - B r) (gaussianReal 0 (t - r).toNNReal) P ∧
        Indep ((borel ℝ).comap (B t - B r)) (F.filtration r) P) ∧
      IsStoppingTime F.filtration τ ∧
      (∀ ω, τ ω ∈ Icc s (s + m)) ∧
      (∀ ω t, t ∈ Icc s (s + m) →
        C' t ω = B t ω + ∫ r in s..min t (τ ω), clippedTiltDrift a (C r ω)) ∧
      (∀ ω t, t ∈ Icc s (τ ω) → C' t ω = C t ω) ∧
      (∀ ω, τ ω = sourceStopTime m s D (fun t => C t ω) (G ω)) ∧
      (∀ᵐ ω ∂P, τ ω = sourceStopTime m s D (fun t => C' t ω) (H ω)) ∧
      (∀ᵐ ω ∂P, ∀ r, H ω r = ∫ y, w y * regularizedCoeff η (v ω r y)) ∧
      Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2) ∧
      (∀ ω t x, t ≤ 0 → v ω t x = d.val ω t x) ∧
      (∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, p.1 ≤ T →
        Integrable (fun ω => v ω p.1 p.2 ^ 2) P ∧ (∫ ω, v ω p.1 p.2 ^ 2 ∂P) ≤ M) ∧
      (∀ t > 0, t ≤ s + m → ∀ x, ∀ᵐ ω ∂P, t ≤ τ ω → u ω t x = v ω t x) ∧
      ∀ t > 0, ∀ x, ControlledMildAt W η d
        (stopControl τ (clippedTiltControl s (s + m) a C' w)) v t x := by
  have hsT : s ≤ s + m := le_add_of_nonneg_right hm.le
  obtain ⟨B, hBm, hBc, hB₀, hBinc⟩ := W.exists_spatialBrownian_with_walsh hs hsT hw hL hunit
  obtain ⟨C, C', u, v, G, H, τ, hτ, hτs, _, _, _, _, hC', hCeq, hτG, hτH, hH, hv, hv₀, hV,
    hAgree, hMild⟩ :=
    W.exists_regularized_stoppedTiltReplay_withCoordinate hη hs hm D a d hw hwi hR hbound B hBm hBc
  exact ⟨B, C, C', u, v, G, H, τ, hBm, hBc, hB₀, hBinc, hτ, hτs, hC', hCeq, hτG, hτH,
    hH, hv, hv₀, hV, hAgree, hMild⟩

end SBM
