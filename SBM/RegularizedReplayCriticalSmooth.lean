import SBM.RegularizedCriticalWeightedEvolution
import SBM.RegularizedFrozenMassMoments
import SBM.CriticalAbsorptionEnvelope

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1700000 in
/-- The smooth critical weighted estimate for the actual frozen replay
pair. The mass and backward heat inputs come from the replay's own
Walsh identities. -/
theorem RegularizedReplayState.exists_frozen_critical_smooth
    {η a H A : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haH : a ≤ H)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitU : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 H → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 H → 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc a H, ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {mass₀ z q₀ : ℝ} (hmass₀ : 0 ≤ mass₀) (hz : 0 ≤ z) (hq₀ : 0 ≤ q₀)
    (hMass₀ : ∀ᵐ ω ∂P, (∫ x, U.field ω a x) ≤ mass₀)
    (hGap₀ : ∀ᵐ ω ∂P, (∫ x, U.field ω a x - V.field ω a x) ≤ z)
    {ρ φ : ℝ → ℝ} (hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ) (hρc : HasCompactSupport ρ)
    (hρB : ∀ x, ρ x ∈ Icc 0 q₀) (hρMass : (∫ x, ρ x) ≤ 2 * q₀)
    (hφ : Continuous φ) (hφI : Integrable φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1) :
    let S := H - a
    ∃ Fρ : ℝ × ℝ → ℝ, Measurable Fρ ∧
      (∀ s ∈ Icc 0 H, ∀ x, Fρ (s, x) ∈ Icc 0 q₀ ∧ Fρ (s, x) = quadraticAbsorptionMap ρ Fρ 0 s x) ∧
      (∫ ω, Real.exp (-(∫ x, Fρ (S, x) * V.field ω a x)) *
        (∫ x, heatFlow φ S x * (U.field ω a x - V.field ω a x)) ∂P) / (1 + q₀ * S / 2) -
          (Real.sqrt η * (Real.sqrt 2 * (q₀ * Real.sqrt q₀)) * z) * S ≤
        ∫ ω, Real.exp (-(∫ x, ρ x * V.field ω H x)) *
          (∫ x, φ x * (U.field ω H x - V.field ω H x)) ∂P := by
  intro S
  have hH := ha.le.trans haH
  have hEnd : a + S = H := by unfold S; ring
  have hφB (x : ℝ) : |φ x| ≤ 1 := (abs_of_nonneg (hφ₀ x)).trans_le (hφ₁ x)
  obtain ⟨Fρ, D, hFρ, hD, hMild, hG, hBounds⟩ :=
    exists_critical_backward_absorption_test hρ hρc hq₀ hH hρB hρMass
  obtain ⟨L, hL, hLc, hMass, hLi, hL₂, hL₀⟩ :=
    U.exists_frozen_shifted_mass_moments hη hf hfI hBf ha haH hSupU hPosU hMass₀
  let b := regularizedDriftSource η U.control U.field
  let c := regularizedDriftSource η V.control V.field
  have hb := predictable_regularizedDriftSource η U.control U.field U.control_predictable U.field_predictable
  have hc := predictable_regularizedDriftSource η V.control V.field V.control_predictable V.field_predictable
  have hbI := (U.integrableSource_of_support hη hSupU).1
  have hcI := (V.integrableSource_of_support hη hSupV).1
  have hFreezeB (ω : Ω) (r x : ℝ) (hr : a < r) : b ω r x = 0 := by
    have he := hSupU ω r x (ha.trans hr) (fun h => hr.not_ge h.1.2)
    simp [b, regularizedDriftSource, he]
  have hFreezeC (ω : Ω) (r x : ℝ) (hr : a < r) : c ω r x = 0 := by
    have he := hSupV ω r x (ha.trans hr) (fun h => hr.not_ge h.1.2)
    simp [c, regularizedDriftSource, he]
  have hPos (t : ℝ) (ht : t ∈ Icc a H) : t ∈ Ioc 0 H := ⟨ha.trans_le ht.1, ht.2⟩
  have hOrder (t : ℝ) (ht : t ∈ Icc a H) : ∀ᵐ ω ∂P,
      ∀ x, 0 ≤ V.field ω t x ∧ V.field ω t x ≤ U.field ω t x :=
    (hOrd t ht).mono fun ω he x => ⟨hPosV ω t x (hPos t ht), he x⟩
  have hSpatial (t : ℝ) (ht : t ∈ Icc a H) : ∀ᵐ ω ∂P, Integrable (U.field ω t) ∧ Integrable (V.field ω t) :=
    (U.integrable_spatial_field hη hf hfI hBf (hPos t ht).1 hSupU
      (fun ω x => hPosU ω t x (hPos t ht))).prod_right_ae.and
        (V.integrable_spatial_field hη hf hfI hBf (hPos t ht).1 hSupV
          (fun ω x => hPosV ω t x (hPos t ht))).prod_right_ae
  let U' := U.prescribedMildOn (T := H) hf hBf hInitU
  let V' := V.prescribedMildOn (T := H) hf hBf hInitV
  have hGap : ∀ᵐ ω ∂P, Integrable (fun x => U.field ω a x - V.field ω a x) ∧
      (∀ x, 0 ≤ U.field ω a x - V.field ω a x) ∧
      (∫ x, U.field ω a x - V.field ω a x) ≤ z := by
    filter_upwards [hSpatial a ⟨le_rfl, haH⟩, hOrd a ⟨le_rfl, haH⟩, hGap₀] with ω hi ho hm
    exact ⟨hi.1.sub hi.2, fun x => sub_nonneg.mpr (ho x), hm⟩
  have hYmean (r : ℝ) (hr : r ∈ Icc 0 S) :
      (∫ ω, (∫ x, heatFlow φ (H - (a + r)) x * (U.field ω (a + r) x - V.field ω (a + r) x)) ∂P) ≤ z := by
    have htH : a + r ≤ H := by linarith [hr.2, hEnd]
    exact (U'.frozen_backward_heat_gap_mean_le hη ha (le_add_of_nonneg_right hr.1) htH htH
      hf hfI V' hb hc hbI hcI hFreezeB hFreezeC hφ hφI hφ₀ hφ₁ hGap).2
  have hEv := U'.frozen_critical_weighted_lower hη ha haH le_rfl hq₀ hf hfI V' hb hc hbI hcI hFreezeB hFreezeC
    hG hD (fun s hs x => (hBounds s hs).2 x |>.1)
    (fun s hs x => (hBounds s ⟨ha.le.trans hs.1, hs.2⟩).2 x |>.2)
    (fun s hs => (hBounds s ⟨ha.le.trans hs.1, hs.2⟩).1)
    hφ hφI hφ₀ hφB hOrder hSpatial L hL.adapted hLc hMass
    (fun r _ => hLi r) hL₂ hmass₀ hL₀ hz hYmean
  dsimp only at hEv
  have hHa : H - a = S := rfl
  have hZero : heatFlow φ 0 = φ := by funext x; simp [heatFlow]
  simp only [add_zero, hHa, clampTime_eq_self (show a ∈ Icc 0 H from ⟨ha.le, haH⟩),
    hEnd, sub_self, clampTime_eq_self (show H ∈ Icc 0 H from ⟨hH, le_rfl⟩),
    hG.terminal, hZero] at hEv
  refine ⟨Fρ, hFρ, ?_, ?_⟩
  · intro s hs x
    have ht : H - s ∈ Icc 0 H := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have hr := hG.nonneg_bounded (H - s, x) ⟨ht, mem_univ _⟩
    have he : backwardAbsorptionTest H Fρ (H - s, x) = Fρ (s, x) := by
      unfold backwardAbsorptionTest
      rw [show H - (H - s) = s by ring]
    rw [he] at hr
    exact ⟨hr, hMild (s, x) ⟨hs.1, mem_univ _⟩⟩
  · change _ ≤ _
    simpa only [backwardAbsorptionTest] using hEv

end SBM
