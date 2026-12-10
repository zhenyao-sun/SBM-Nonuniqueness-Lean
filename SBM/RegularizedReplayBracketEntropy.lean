import SBM.RegularizedFrozenBracketEntropy
import SBM.RegularizedFrozenMassMoments

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1700000 in
/-- The normalized bracket entropy estimate with the actual continuous
replay masses. The unit frozen slab starts with a fixed gap mass z. -/
theorem RegularizedReplayState.frozen_bracket_entropy
    {η a A : ℝ} (hη : 0 ≤ η) (ha : 0 < a)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitU : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 (a + 1) → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 (a + 1) → 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc a (a + 1), ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {mass₀ z K : ℝ} (hmass₀ : 0 ≤ mass₀) (hz : 0 < z) (hK : 0 ≤ K)
    (hMass₀ : ∀ᵐ ω ∂P, (∫ x, U.field ω a x) ≤ mass₀)
    (hGap₀ : ∀ᵐ ω ∂P, (∫ x, U.field ω a x - V.field ω a x) = z)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ))) {D C : ℝ}
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ 1) (hD : ∀ x, |deriv φ x| ≤ D)
    (hC : 0 ≤ C) (hΔB : ∀ x, |deriv (deriv φ) x| ≤ C * Real.sqrt (φ x)) :
    let Z (r : ℝ) (ω : Ω) := (∫ x, U.field ω (a + r) x - V.field ω (a + r) x) / z
    let p (r : ℝ) (ω : Ω) := (∫ x, φ x * (U.field ω (a + r) x - V.field ω (a + r) x)) / z
    let α (r : ℝ) (ω : Ω) := (∫ x, φ x ^ 2 *
      (regularizedCoeff η (U.field ω (a + r) x) - regularizedCoeff η (V.field ω (a + r) x)) ^ 2) / z ^ 2
    let B := ∫ ω, Z 1 ω * min K (Real.log (max 1 (Z 1 ω))) ∂P
    ((∫⁻ w, ENNReal.ofReal
        (if 0 < p w.1 w.2 ∧ p w.1 w.2 < Real.exp K then α w.1 w.2 / p w.1 w.2 else 0)
      ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod P) ≤
      ENNReal.ofReal (2 * (4 + B + (C / 2) * (10 + B)))) ∧
    0 ≤ B ∧ Integrable (uncurry Z) ((volume.restrict (Ioc (0 : ℝ) 1)).prod P) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ ω, Z t ω * min K (Real.log (max 1 (Z t ω))) ∂P) ≤ B + 4 := by
  intro Z p α B
  have haT : a ≤ a + 1 := le_add_of_nonneg_right zero_le_one
  have hClock : a + 1 - a = 1 := by ring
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
  have hPos (t : ℝ) (ht : t ∈ Icc a (a + 1)) : t ∈ Ioc 0 (a + 1) := ⟨ha.trans_le ht.1, ht.2⟩
  have hOrder (t : ℝ) (ht : t ∈ Icc a (a + 1)) : ∀ᵐ ω ∂P,
      ∀ x, 0 ≤ V.field ω t x ∧ V.field ω t x ≤ U.field ω t x :=
    (hOrd t ht).mono fun ω he x => ⟨hPosV ω t x (hPos t ht), he x⟩
  have hSpatial (t : ℝ) (ht : t ∈ Icc a (a + 1)) : ∀ᵐ ω ∂P,
      Integrable (U.field ω t) ∧ Integrable (V.field ω t) :=
    (U.integrable_spatial_field hη hf hfI hBf (hPos t ht).1 hSupU
      (fun ω x => hPosU ω t x (hPos t ht))).prod_right_ae.and
        (V.integrable_spatial_field hη hf hfI hBf (hPos t ht).1 hSupV
          (fun ω x => hPosV ω t x (hPos t ht))).prod_right_ae
  have hMlower₀ : ∀ᵐ ω ∂P, ∫ x, V.field ω a x ≤ mass₀ := by
    filter_upwards [hMass₀, hOrd a ⟨le_rfl, haT⟩, hSpatial a ⟨le_rfl, haT⟩] with ω hm ho hi
    exact (integral_mono hi.2 hi.1 ho).trans hm
  obtain ⟨L, hLm, hLc, hLe, _, hLi, hL₀⟩ :=
    U.exists_frozen_shifted_mass_moments hη hf hfI hBf ha haT hSupU hPosU hMass₀
  obtain ⟨Q, hQm, hQc, hQe, _, hQi, _⟩ :=
    V.exists_frozen_shifted_mass_moments hη hf hfI hBf ha haT hSupV hPosV hMlower₀
  let M (r : ℝ) (ω : Ω) := (L r ω - Q r ω) / z
  let F' := reindexFiltration F.filtration (frozenSlabTime a 1) (monotone_frozenSlabTime a 1)
  have hLm' : Martingale L F' P := by simpa only [F', hClock] using hLm
  have hQm' : Martingale Q F' P := by simpa only [F', hClock] using hQm
  have hMm : Martingale M F' P := by
    convert (hLm'.sub hQm').smul z⁻¹ using 1
    funext r ω
    change (L r ω - Q r ω) / z = z⁻¹ * (L r ω - Q r ω)
    rw [div_eq_inv_mul]
  have hMc (ω : Ω) : Continuous (fun r => M r ω) := ((hLc ω).sub (hQc ω)).div_const z
  have hMe (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : M r =ᵐ[P] Z r := by
    have hr' : r ∈ Icc 0 (a + 1 - a) := by simpa only [hClock] using hr
    filter_upwards [hLe r hr', hQe r hr', hSpatial _ ⟨le_add_of_nonneg_right hr.1, add_le_add_left hr.2 _⟩]
      with ω hL hQ hi
    simp only [M, Z, hL, hQ, integral_sub hi.1 hi.2]
  have hM₀ : M 0 =ᵐ[P] fun _ => 1 := by
    filter_upwards [hMe 0 ⟨le_rfl, zero_le_one⟩, hGap₀] with ω he h
    simpa only [Z, add_zero, h, div_self hz.ne'] using he
  have hine := (U.prescribedMildOn (T := a + 1) hf hBf hInitU).frozen_normalized_bracket_entropy
    hη ha hf hfI hBf (V.prescribedMildOn (T := a + 1) hf hBf hInitV)
    hb hc hbI hcI hFreezeB hFreezeC hφ hφ₁ hφ₂ hΔ hφ₀ hφB hD hC hΔB
    hOrder hSpatial L M hLm'.adapted hLc (by simpa only [hClock] using hLe)
    (by
      haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
      exact ((by simpa only [hClock] using hLi : MemLp (uncurry L) 2
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod P))).integrable (by norm_num))
    hMm hMc hmass₀ hL₀ hz hK hM₀ hMe
  have hSame : (∫ ω, M 1 ω * min K (Real.log (max 1 (M 1 ω))) ∂P) = B :=
    integral_congr_ae ((hMe 1 ⟨zero_le_one, le_rfl⟩).mono fun ω h => by simp only [h])
  dsimp only at hine
  rw [hSame] at hine
  let μ := (volume.restrict (Ioc (0 : ℝ) 1)).prod P
  have hZ₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ᵐ[P] Z t := by
    filter_upwards [hOrd _ ⟨le_add_of_nonneg_right ht.1, add_le_add_left ht.2 _⟩] with ω ho
    exact div_nonneg (integral_nonneg (fun x => sub_nonneg.mpr (ho x))) hz.le
  have hB₀ : 0 ≤ B := integral_nonneg_of_ae
    ((hZ₀ 1 ⟨zero_le_one, le_rfl⟩).mono fun ω h => mul_nonneg h
      (le_min hK (Real.log_nonneg (le_max_left _ _))))
  have hmM : Measurable (uncurry M) := measurable_uncurry_of_continuous_of_measurable hMc
    (fun r => (hMm.adapted r).measurable.mono (F'.le r) le_rfl)
  have hmZ : Measurable (uncurry Z) := by
    have ht : Measurable (fun w : (ℝ × Ω) × ℝ => (w.1.2, a + w.1.1, w.2)) :=
      measurable_fst.snd.prodMk ((measurable_const.add measurable_fst.fst).prodMk measurable_snd)
    have hu := (U.field_predictable.mono F.predictable_le le_rfl).comp ht
    have hv := (V.field_predictable.mono F.predictable_le le_rfl).comp ht
    exact ((hu.sub hv).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _
  have heZ : uncurry M =ᵐ[μ] uncurry Z := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hmM hmZ)).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
    exact hMe r (Ioc_subset_Icc_self hr)
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
  have hLi' : Integrable (uncurry L) μ :=
    ((by simpa only [μ, hClock] using hLi : MemLp (uncurry L) 2 μ)).integrable (by norm_num)
  have hQi' : Integrable (uncurry Q) μ :=
    ((by simpa only [μ, hClock] using hQi : MemLp (uncurry Q) 2 μ)).integrable (by norm_num)
  have hMi : Integrable (uncurry M) μ := (hLi'.sub hQi').div_const _
  refine ⟨hine, hB₀, hMi.congr heZ, fun t ht => ?_⟩
  have hMean : (∫ ω, M 1 ω ∂P) = 1 := by
    rw [← integral_condExp (F'.le 0), integral_congr_ae (hMm.condExp_ae_eq zero_le_one),
      integral_congr_ae hM₀]
    simp
  have hClip := clippedLogMoment_condExp_le (F'.le t) hK (hMm.integrable 1)
    (by filter_upwards [hMe 1 ⟨zero_le_one, le_rfl⟩, hZ₀ 1 ⟨zero_le_one, le_rfl⟩] with ω he h; rwa [he])
    hMean
  have hEq := (hMm.condExp_ae_eq ht.2).trans (hMe t ht)
  dsimp only at hClip
  have heClip :
      (∫ ω, P[M 1 | F' t] ω * min K (Real.log (max 1 (P[M 1 | F' t] ω))) ∂P) =
        ∫ ω, Z t ω * min K (Real.log (max 1 (Z t ω))) ∂P :=
    integral_congr_ae (hEq.mono fun ω h => by simp only [h])
  rw [heClip, hSame] at hClip
  exact hClip

end SBM
