import SBM.RegularizedCriticalConditionalEvolution
import SBM.FrozenConditionalWalshMean
import SBM.RegularizedFrozenMassMoments
import SBM.CriticalAbsorptionEnvelope

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1700000 in
/-- The conditioned smooth weighted estimate for the actual frozen
replay pair, using its mass and conserved normalized backward gap. -/
theorem RegularizedReplayState.exists_frozen_critical_smooth_initial_event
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
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {w : Ω → ℝ} {R mass₀ z q₀ M₀ : ℝ} (hmass₀ : 0 ≤ mass₀) (hz : 0 ≤ z) (hq₀ : 0 ≤ q₀)
    (hw : StronglyMeasurable[F.filtration a] w) (hR : 0 ≤ R)
    (hw₀ : ∀ ω, 0 ≤ w ω) (hwB : ∀ ω, w ω ≤ R)
    (hMass₀ : ∀ᵐ ω ∂P[|E], (∫ x, U.field ω a x) ≤ mass₀)
    (hGap₀ : ∀ᵐ ω ∂P[|E], w ω * (∫ x, U.field ω a x - V.field ω a x) ≤ z)
    {ρ φ : ℝ → ℝ} (hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ) (hρc : HasCompactSupport ρ)
    (hρB : ∀ x, ρ x ∈ Icc 0 q₀) (hρMass : (∫ x, ρ x) ≤ M₀)
    (hφ : Continuous φ) (hφI : Integrable φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1) :
    let S := H - a
    ∃ Fρ : ℝ × ℝ → ℝ, Measurable Fρ ∧
      (∀ s ∈ Icc 0 H, ∀ x, Fρ (s, x) ∈ Icc 0 q₀ ∧ Fρ (s, x) = quadraticAbsorptionMap ρ Fρ 0 s x) ∧
      (∫ ω, Real.exp (-(∫ x, Fρ (S, x) * V.field ω a x)) *
        (w ω * ∫ x, heatFlow φ S x * (U.field ω a x - V.field ω a x)) ∂P[|E]) / (1 + q₀ * S / 2) -
          (Real.sqrt η * (q₀ * Real.sqrt M₀) * z) * S ≤
        ∫ ω, Real.exp (-(∫ x, ρ x * V.field ω H x)) *
          (w ω * ∫ x, φ x * (U.field ω H x - V.field ω H x)) ∂P[|E] := by
  intro S
  let Q := P[|E]
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  have hQP : Q ≪ P := cond_absolutelyContinuous
  have hS : 0 ≤ S := sub_nonneg.mpr haH
  have hwm : Measurable w := hw.measurable.mono (F.filtration.le a) le_rfl
  have hwN (ω : Ω) : ‖w ω‖ ≤ R := (Real.norm_of_nonneg (hw₀ ω)).trans_le (hwB ω)
  have hH := ha.le.trans haH
  have hEnd : a + S = H := by unfold S; ring
  have hφB (x : ℝ) : |φ x| ≤ 1 := (abs_of_nonneg (hφ₀ x)).trans_le (hφ₁ x)
  obtain ⟨Fρ, D, hFρ, hD, hMild, hG, hBounds⟩ :=
    exists_critical_backward_absorption_test_of_mass hρ hρc hq₀ hH hρB hρMass
  obtain ⟨L, hL, hLc, hMass, hLi, hL₂⟩ :=
    U.exists_frozen_shifted_mass_moments_unbounded hη hf hfI hBf ha haH hSupU hPosU
  have hL₀ : ∀ᵐ ω ∂Q, L 0 ω ≤ mass₀ := by
    filter_upwards [hQP.ae_le (hMass 0 ⟨le_rfl, hS⟩), hMass₀] with ω he hb
    exact he.trans_le (by simpa only [add_zero] using hb)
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
  obtain ⟨J, K, _, _, hPair⟩ := U'.exists_frozen_backward_pair hη ha haH le_rfl hf hfI V'
    hb hc hbI hcI hFreezeB hFreezeC hG hD (fun s hs x => (hBounds s hs).2 x |>.1)
    hφ hφI hφB
  let Y (r : ℝ) (ω : Ω) := ∫ x, heatFlow φ (H - (a + r)) x *
    (U.field ω (a + r) x - V.field ω (a + r) x)
  have hY₀ : Measurable (Y 0) := by
    have hmap : Measurable (fun z : Ω × ℝ => (z.1, a + 0, z.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    have hum := (U.field_predictable.mono F.predictable_le le_rfl).comp hmap
    have hvm := (V.field_predictable.mono F.predictable_le le_rfl).comp hmap
    have hψm : Measurable (heatFlow φ (H - (a + 0))) :=
      (measurable_heatFlow_pair hφ.measurable).comp (measurable_const.prodMk measurable_id)
    exact (((hψm.comp measurable_snd).mul (hum.sub hvm)).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  have hYB : ∀ᵐ ω ∂Q, 0 ≤ w ω * Y 0 ω ∧ w ω * Y 0 ω ≤ z := by
    filter_upwards [hQP.ae_le (hSpatial a ⟨le_rfl, haH⟩),
      hQP.ae_le (hOrd a ⟨le_rfl, haH⟩), hGap₀] with ω hi ho hz'
    let ψ := heatFlow φ (H - a)
    have hψm : Measurable ψ :=
      (measurable_heatFlow_pair hφ.measurable).comp (measurable_const.prodMk measurable_id)
    have hψB (x : ℝ) : |ψ x| ≤ 1 := abs_heatFlow_le hφ.measurable hφB _ _
    have hI : Integrable (fun x => ψ x * (U.field ω a x - V.field ω a x)) :=
      (hi.1.sub hi.2).bdd_mul hψm.aestronglyMeasurable
        ⟨1, fun x => (Real.norm_eq_abs _).trans_le (hψB x)⟩
    have hY : Y 0 ω ≤ ∫ x, U.field ω a x - V.field ω a x := by
      simp only [Y, add_zero]
      exact integral_mono hI (hi.1.sub hi.2) (fun x => by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((le_abs_self (ψ x)).trans (hψB x)) (sub_nonneg.mpr (ho x)))
    have hP : 0 ≤ Y 0 ω := by
      simp only [Y, add_zero]
      exact integral_nonneg fun x => mul_nonneg (heatFlow_nonneg_of_nonneg hφ₀ _ _) (sub_nonneg.mpr (ho x))
    exact ⟨mul_nonneg (hw₀ ω) hP, (mul_le_mul_of_nonneg_left hY (hw₀ ω)).trans hz'⟩
  have hYI : Integrable (fun ω => w ω * Y 0 ω) Q :=
    (integrable_const z).mono' (hwm.mul hY₀).aestronglyMeasurable
      (hYB.mono fun ω h => (Real.norm_of_nonneg h.1).trans_le h.2)
  have hKa : W.walshProcess K a =ᵐ[P] 0 := by
    filter_upwards [(hPair a ⟨le_rfl, haH⟩).2] with ω he
    simpa only [sub_self, Pi.zero_apply] using he.symm
  have hYmean (r : ℝ) (hr : r ∈ Icc 0 S) : (∫ ω, w ω * Y r ω ∂Q) ≤ z := by
    have htr : a + r ∈ Icc a H := ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2, hEnd]⟩
    have hc : frozenSlabTime a S r = a + r := by simp [frozenSlabTime, min_eq_right hr.2, max_eq_right hr.1]
    have hMean := W.integral_initial_weight_shifted_walsh hS K hE hEP hw hwN r
    rw [hc] at hMean
    have hi : Integrable (fun ω => w ω * (W.walshProcess K (a + r) ω - W.walshProcess K a ω)) Q :=
      (integrable_cond_initial_event hEP (((W.memLp_walshProcess K (a + r)).sub
        (W.memLp_walshProcess K a)).integrable (by norm_num))).bdd_mul hwm.aestronglyMeasurable ⟨R, hwN⟩
    have he : (fun ω => w ω * Y r ω) =ᵐ[Q] fun ω =>
        w ω * Y 0 ω + w ω * (W.walshProcess K (a + r) ω - W.walshProcess K a ω) := by
      filter_upwards [hQP.ae_le (hPair (a + r) htr).2, hQP.ae_le hKa] with ω he h₀
      rw [h₀, Pi.zero_apply, sub_zero]
      have hy : Y r ω - Y 0 ω = W.walshProcess K (a + r) ω := by
        simpa only [Y, add_zero] using he
      rw [show Y r ω = Y 0 ω + W.walshProcess K (a + r) ω by linarith [hy], mul_add]
    rw [integral_congr_ae he, integral_add hYI hi, hMean, add_zero]
    simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
      integral_mono_ae hYI (integrable_const z) (hYB.mono fun _ h => h.2)
  have hEv := U'.frozen_critical_weighted_lower_initial_event hη ha haH le_rfl hq₀ hf hfI V' hb hc hbI hcI hFreezeB hFreezeC
    hG hD (fun s hs x => (hBounds s hs).2 x |>.1)
    (fun s hs x => (hBounds s ⟨ha.le.trans hs.1, hs.2⟩).2 x |>.2)
    (fun s hs => (hBounds s ⟨ha.le.trans hs.1, hs.2⟩).1)
    hφ hφI hφ₀ hφB hOrder hSpatial L hL.adapted hLc hMass
    (fun r _ => hLi r) hL₂ hE hEP hmass₀ hL₀ hz hw hR hw₀ hwB hYmean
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
