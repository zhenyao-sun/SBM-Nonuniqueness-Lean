import SBM.RegularizedConditionalBracketUnit
import SBM.RegularizedReplayConditionalGapMass

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2100000 in
/-- The actual ordered replay's unit-clock bracket entropy, with the
random physical start mass removed by its initial reciprocal. -/
theorem RegularizedReplayState.frozen_conditional_bracket_entropy
    {η a m A : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hm : 0 < m)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitU : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 (a + m) → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 (a + m) → 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc a (a + m), ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hStart : ∀ ω ∈ E, δ ≤ ∫ x, U.field ω a x - V.field ω a x)
    {mass₀ K J : ℝ} (hmass₀ : 0 ≤ mass₀) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hMass₀ : ∀ᵐ ω ∂P[|E], (∫ x, U.field ω a x) ≤ mass₀)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ))) {D : ℝ}
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ 1) (hD : ∀ x, |deriv φ x| ≤ D)
    (hCurv : ∀ x, |deriv (deriv φ) x| ≤ (J / m) * Real.sqrt (φ x)) :
    let Q := P[|E]
    let z (ω : Ω) := ∫ x, U.field ω a x - V.field ω a x
    let w := E.indicator (fun ω => (z ω)⁻¹)
    let N (r : ℝ) (ω : Ω) := w ω * ∫ x, U.field ω (a + m * r) x - V.field ω (a + m * r) x
    let p (r : ℝ) (ω : Ω) := w ω * ∫ x, φ x * (U.field ω (a + m * r) x - V.field ω (a + m * r) x)
    let α (r : ℝ) (ω : Ω) := m * (w ω ^ 2 * ∫ x, φ x ^ 2 *
      (regularizedCoeff η (U.field ω (a + m * r) x) - regularizedCoeff η (V.field ω (a + m * r) x)) ^ 2)
    let B := ∫ ω, N 1 ω * min K (Real.log (max 1 (N 1 ω))) ∂Q
    ((∫⁻ r, ENNReal.ofReal (if 0 < p r.1 r.2 ∧ p r.1 r.2 < Real.exp K then α r.1 r.2 / p r.1 r.2 else 0)
      ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod Q) ≤
        ENNReal.ofReal (2 * (4 + B + (J / 2) * (10 + B)))) ∧
    0 ≤ B ∧ Integrable (uncurry N) ((volume.restrict (Ioc (0 : ℝ) 1)).prod Q) ∧
    ∀ r ∈ Icc (0 : ℝ) 1,
      (∫ ω, N r ω * min K (Real.log (max 1 (N r ω))) ∂Q) ≤ B + 4 := by
  intro Q z w N p α B
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  have hQP : Q ≪ P := cond_absolutelyContinuous
  have haT : a ≤ a + m := le_add_of_nonneg_right hm.le
  have hClock : a + m - a = m := by ring
  let b := regularizedDriftSource η U.control U.field
  let c := regularizedDriftSource η V.control V.field
  have hb := predictable_regularizedDriftSource η U.control U.field U.control_predictable U.field_predictable
  have hc := predictable_regularizedDriftSource η V.control V.field V.control_predictable V.field_predictable
  have hbI := (U.integrableSource_of_support hη hSupU).1.prod_right_ae
  have hcI := (V.integrableSource_of_support hη hSupV).1.prod_right_ae
  have hFreezeB (ω : Ω) (r x : ℝ) (hr : a < r) : b ω r x = 0 := by
    have he := hSupU ω r x (ha.trans hr) (fun h => hr.not_ge h.1.2)
    simp [b, regularizedDriftSource, he]
  have hFreezeC (ω : Ω) (r x : ℝ) (hr : a < r) : c ω r x = 0 := by
    have he := hSupV ω r x (ha.trans hr) (fun h => hr.not_ge h.1.2)
    simp [c, regularizedDriftSource, he]
  have hPos (t : ℝ) (ht : t ∈ Icc a (a + m)) : t ∈ Ioc 0 (a + m) := ⟨ha.trans_le ht.1, ht.2⟩
  have hOrder (t : ℝ) (ht : t ∈ Icc a (a + m)) : ∀ᵐ ω ∂P,
      ∀ x, 0 ≤ V.field ω t x ∧ V.field ω t x ≤ U.field ω t x :=
    (hOrd t ht).mono fun ω he x => ⟨hPosV ω t x (hPos t ht), he x⟩
  have hSpatial (t : ℝ) (ht : t ∈ Icc a (a + m)) : ∀ᵐ ω ∂P,
      Integrable (U.field ω t) ∧ Integrable (V.field ω t) :=
    (U.integrable_spatial_field hη hf hfI hBf (hPos t ht).1 hSupU
      (fun ω x => hPosU ω t x (hPos t ht))).prod_right_ae.and
        (V.integrable_spatial_field hη hf hfI hBf (hPos t ht).1 hSupV
          (fun ω x => hPosV ω t x (hPos t ht))).prod_right_ae
  obtain ⟨L, hLm, hLc, hLe, _, hLi⟩ :=
    U.exists_frozen_shifted_mass_moments_unbounded hη hf hfI hBf ha haT hSupU hPosU
  obtain ⟨hw, hwB, M, hM, hMc, hMe, hM₀, _, hMi⟩ :=
    U.exists_frozen_conditional_gap_mass hη ha haT hf hfI hBf V hSupU hSupV hPosU hPosV hOrd hE hEP hδ hStart
  simp only [hClock] at hLm hLe hLi hM hMe hMi
  have hL₀ : ∀ᵐ ω ∂Q, L 0 ω ≤ mass₀ := by
    filter_upwards [hQP.ae_le (hLe 0 ⟨le_rfl, hm.le⟩), hMass₀] with ω he hb
    exact he.trans_le (by simpa only [add_zero] using hb)
  have hMu : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) m)) := ⟨by simp [Real.volume_Ioc]⟩
  have hLi' : Integrable (uncurry L) ((volume.restrict (Ioc (0 : ℝ) m)).prod P) :=
    hLi.integrable (by norm_num)
  have hφabs (x : ℝ) : |φ x| ≤ 1 := (abs_of_nonneg (hφ₀ x)).trans_le (hφB x)
  have hΔB (x : ℝ) : |deriv (deriv φ) x| ≤ J / m := (hCurv x).trans
    (by simpa only [Real.sqrt_one, mul_one] using
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hφB x)) (div_nonneg hJ hm.le))
  have hGrowth := (U.prescribedMildOn (T := a + m) hf hBf hInitU).frozen_conditional_bracket_unit
    hη ha hm hf hfI hBf (V.prescribedMildOn (T := a + m) hf hBf hInitV)
    hb hc hbI hcI hFreezeB hFreezeC hφ hφ₁ hφ₂ hΔ hφabs hD hΔB
    hOrder hSpatial L hLm.adapted hLc hLe hLi' hE hEP hmass₀ hL₀ (inv_nonneg.mpr hδ.le) hw
    (fun ω => (hwB ω).1) (fun ω => (hwB ω).2) hφ₀ hφB hJ hK hCurv M hM hMc hM₀ hMe
  let M₁ (r : ℝ) (ω : Ω) := M (m * r) ω
  have he (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : M₁ r =ᵐ[Q] N r :=
    hMe _ ⟨mul_nonneg hm.le hr.1, mul_le_of_le_one_right hm.le hr.2⟩
  have hB : (∫ ω, M m ω * min K (Real.log (max 1 (M m ω))) ∂Q) = B := by
    refine integral_congr_ae ((he 1 ⟨zero_le_one, le_rfl⟩).mono fun ω h => ?_)
    simpa only [M₁, mul_one] using congrArg (fun v => v * min K (Real.log (max 1 v))) h
  dsimp only at hGrowth
  rw [hB] at hGrowth
  refine ⟨hGrowth.1, hGrowth.2.1, ?_, fun r hr => ?_⟩
  · have hMm : Measurable (uncurry M) := measurable_uncurry_of_continuous_of_measurable hMc
      (fun r => (hM.adapted r).measurable.mono (F.filtration.le _) le_rfl)
    have hM₁m : Measurable (uncurry M₁) :=
      hMm.comp ((measurable_fst.const_mul m).prodMk measurable_snd)
    have hp : Measurable (fun w : (ℝ × Ω) × ℝ => (w.1.2, a + m * w.1.1, w.2)) :=
      measurable_fst.snd.prodMk (((measurable_fst.fst.const_mul m).const_add a).prodMk measurable_snd)
    have hu := (U.field_predictable.mono F.predictable_le le_rfl).comp hp
    have hv := (V.field_predictable.mono F.predictable_le le_rfl).comp hp
    have hNm : Measurable (uncurry N) := ((hw.measurable.mono (F.filtration.le a) le_rfl).comp measurable_snd).mul
      ((hu.sub hv).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have he' : uncurry M₁ =ᵐ[(volume.restrict (Ioc (0 : ℝ) 1)).prod Q] uncurry N := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hM₁m hNm)).mpr
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
      exact he r (Ioc_subset_Icc_self hr)
    exact (integrable_time_unit_slab hm hMm (hMi.integrable (by norm_num))).congr he'
  · have hh := hGrowth.2.2 r hr
    have he' : (∫ ω, M (m * r) ω * min K (Real.log (max 1 (M (m * r) ω))) ∂Q) =
        ∫ ω, N r ω * min K (Real.log (max 1 (N r ω))) ∂Q :=
      integral_congr_ae ((he r hr).mono fun ω h => congrArg (fun v => v * min K (Real.log (max 1 v))) h)
    exact he'.symm.le.trans hh

end SBM
