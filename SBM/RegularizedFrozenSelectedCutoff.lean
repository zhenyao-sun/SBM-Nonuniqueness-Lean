import SBM.RegularizedFrozenGapMeasureTransport
import SBM.SelectedGapResponseLower

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2500000 in
/-- Lower bound for an actual surviving frozen gap tested under the
reference selected law. Its selected Gaussian tail and survival loss
enter through the mean normalized gap, with a bounded start mass. -/
theorem RegularizedReplayState.frozen_selected_cutoff_reference_lower
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {a s t T A : ℝ} (ha : 0 < a) (hs : 0 < s) (has : a ≤ s) (hst : s < t) (htT : t ≤ T)
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ r ∈ Icc s t, ∀ ω x, 0 ≤ U.field ω r x)
    (hPosV : ∀ r ∈ Icc s t, ∀ ω x, 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc s t, ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P) (hD₀ : ∀ r ω, 0 ≤ D r ω)
    (hDT : (∫ ω, D T ω ∂P) = 1)
    {E : Set Ω} (hE : MeasurableSet[F.filtration s] E) {d : Ω → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hd : StronglyMeasurable[F.filtration s] d) (hdB : ∀ ω, ‖d ω‖ ≤ R)
    (hd₀ : ∀ ω ∈ E, 0 < d ω)
    (hDgap : ∀ r ∈ Icc s t, ∀ᵐ ω ∂P, ω ∈ E →
      D r ω = d ω * ∫ x, U.field ω r x - V.field ω r x)

    (hEQ : likelihoodMeasure P (D T) E ≠ 0) (hEP : P E ≠ 0)
    (hDs : D s =ᵐ[P] 1)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    {b m h Radius L Mmin δ center : ℝ} (hb : 0 < b) (hm : 0 < m)
    (hmh : m ≤ h) (hv : t - s ≤ h) (hRadius : 0 < Radius)
    (hPlateau : ∀ x, |x - center| < Radius → φ x = 1)
    (hMmin : 0 < Mmin) (hdUpper : ∀ ω ∈ E, d ω ≤ Mmin⁻¹) :
    let Q := likelihoodMeasure P (D T)
    let Q₀ := Q[|E]
    let P₀ := P[|E]
    let Z (r : ℝ) (ω : Ω) (x : ℝ) := U.field ω r x - V.field ω r x
    let ρ (r : ℝ) := normalizedGapMeasure (Z r) E
    let B := (L + Real.sqrt 2) * Real.exp (-(min (b / 4) (1 / 16) * Radius ^ 2) / h)
    (∀ᵐ ω ∂Q₀, Integrable (fun x => Real.exp (b * (x - center) ^ 2 / m)) (ρ s ω) ∧
      (∫ x, Real.exp (b * (x - center) ^ 2 / m) ∂ρ s ω) ≤ L) →
    Q₀.real {ω | τ ω ≤ t} ≤ δ →
    Mmin * (1 - δ - B) ≤ ∫ ω in {ω | t < τ ω}, (∫ x, φ x * Z t ω x) ∂P₀ := by
  intro Q Q₀ P₀ Z ρ B hInit hBad
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability (hD.integrable T)
    (ae_of_all _ (hD₀ T)) hDT
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  letI : IsProbabilityMeasure P₀ := cond_isProbabilityMeasure hEP
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hQ₀Q : Q₀ ≪ Q := cond_absolutelyContinuous
  have hQ₀P := hQ₀Q.trans hQP
  have hP₀P : P₀ ≪ P := cond_absolutelyContinuous
  have hEm := F.filtration.le s _ hE
  have hP₀E : ∀ᵐ ω ∂P₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hEm)
  have hQ₀E : ∀ᵐ ω ∂Q₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hEm)
  let Surv := {ω | t < τ ω}
  have hSurvT : MeasurableSet[F.filtration t] Surv := by
    simpa only [Surv, Set.compl_setOf, not_le] using (hτ.measurableSet_le t).compl
  have hSurv : MeasurableSet Surv := F.filtration.le t _ hSurvT
  have hFail : Survᶜ = {ω | τ ω ≤ t} := by ext ω; simp [Surv]
  let Y := Surv.indicator (fun ω => ∫ x, φ x * Z t ω x)
  let M (ω : Ω) := ∫ x, Z t ω x
  have hField := (F.measurable_predictable_section U.field_predictable t).sub
    (F.measurable_predictable_section V.field_predictable t)
  have hMassm : Measurable[F.filtration t] M := by
    letI : MeasurableSpace Ω := F.filtration t
    exact hField.stronglyMeasurable.integral_prod_right'.measurable
  have hYm : Measurable[F.filtration t] Y := by
    letI : MeasurableSpace Ω := F.filtration t
    exact ((hφ.comp measurable_snd).mul hField).stronglyMeasurable.integral_prod_right'.measurable.indicator hSurvT
  have hUi := U.integrable_spatial_field hη hf hfI hBf (hs.trans_le hst.le)
    hSupU (hPosU t ⟨hst.le, le_rfl⟩)
  have hVi := V.integrable_spatial_field hη hf hfI hBf (hs.trans_le hst.le)
    hSupV (hPosV t ⟨hst.le, le_rfl⟩)
  have hφB (x : ℝ) : |φ x| ≤ 1 := (abs_of_nonneg (hφ₀ x)).trans_le (hφ₁ x)
  have hYi : Integrable Y P₀ := by
    apply integrable_cond_initial_event hEP
    exact (((hUi.sub hVi).bdd_mul (hφ.comp measurable_snd).aestronglyMeasurable
      ⟨1, fun p => by rw [Real.norm_eq_abs]; exact hφB p.2⟩).integral_prod_left).indicator hSurv
  have hPair (ω : Ω) (ho : ∀ x, V.field ω t x ≤ U.field ω t x)
      (hu : Integrable (U.field ω t)) (hv : Integrable (V.field ω t)) :
      0 ≤ Y ω ∧ Y ω ≤ M ω := by
    refine ⟨?_, ?_⟩
    · exact indicator_nonneg (fun _ _ => integral_nonneg fun x =>
        mul_nonneg (hφ₀ x) (sub_nonneg.mpr (ho x))) ω
    · by_cases hw : ω ∈ Surv
      · rw [show Y ω = _ from indicator_of_mem hw _]
        exact integral_mono_of_nonneg (ae_of_all _ fun x =>
          mul_nonneg (hφ₀ x) (sub_nonneg.mpr (ho x)))
          (hu.sub hv) (ae_of_all _ fun x =>
              mul_le_of_le_one_left (sub_nonneg.mpr (ho x)) (hφ₁ x))
      · rw [show Y ω = 0 from indicator_of_notMem hw _]
        exact integral_nonneg fun x => sub_nonneg.mpr (ho x)
  have hYData : ∀ᵐ ω ∂P₀, 0 ≤ Y ω ∧ Y ω ≤ M ω := by
    filter_upwards [hP₀P.ae_le (hOrd t ⟨hst.le, le_rfl⟩),
      hP₀P.ae_le hUi.prod_right_ae, hP₀P.ae_le hVi.prod_right_ae] with ω ho hu hv
    exact hPair ω ho hu hv
  have hDme : Measurable (D t) := (hD.1 t).measurable.mono (F.filtration.le t) le_rfl
  have hdMe : Measurable d := hd.measurable.mono (F.filtration.le s) le_rfl
  have hYd : Integrable (fun ω => d ω * Y ω) P₀ := hYi.bdd_mul hdMe.aestronglyMeasurable ⟨R, hdB⟩
  have hTrim := selected_likelihood_trim_agrees_current F.filtration hD hst.le htT hD₀ hDT hDs hE
  have hId : ∀ᵐ ω ∂P₀, D t ω = d ω * M ω ∧ (Y ω ≠ 0 → 0 < M ω) := by
    filter_upwards [hP₀P.ae_le (hDgap t ⟨hst.le, le_rfl⟩), hP₀E, hYData] with ω he hw hi
    exact ⟨he hw, fun hn => (lt_of_le_of_ne hi.1 (Ne.symm hn)).trans_le hi.2⟩
  have hTransfer := original_selected_gap_pairing_lower (F.filtration.le t)
    hYm hMassm hDme (ae_of_all _ (hD₀ t)) hTrim hYd hYi (hYData.mono fun _ hi => hi.1)
    hId hMmin (hP₀E.mono fun _ hw => hdUpper _ hw)
  obtain ⟨hρm, hρp, hCE⟩ := U.frozen_tilted_measure_condExp_heat hη hf hfI hBf V
    ha hs has hst htT hSupU hSupV hPosU hPosV hOrd hD hD₀ hDT hE hR hd hdB hd₀ hDgap
  have hρP (r : ℝ) (hr : r ∈ Icc s t) : ∀ᵐ ω ∂Q₀, IsProbabilityMeasure (ρ r ω) := by
    filter_upwards [hQ₀Q.ae_le (hρp r hr), hQ₀E] with ω hw he
    exact hw he
  have hρ₁ (r : ℝ) (ω : Ω) : ρ r ω univ ≤ 1 := normalizedGapMeasure_univ_le _ _ _
  have hPm : Measurable (ρ t) := (hρm t ⟨hst.le, le_rfl⟩).mono (F.filtration.le t) le_rfl
  let φTail (x : ℝ) := SelectionAnnularHeat.tailTest Radius (x - center)
  have hφTail : Measurable φTail :=
    (SelectionAnnularHeat.measurable_tailTest Radius).comp (measurable_id.sub_const center)
  have hφTailB (x : ℝ) : |φTail x| ≤ 1 := by
    have h : 0 ≤ φTail x := indicator_nonneg (fun _ _ => zero_le_one) (x - center)
    rw [abs_of_nonneg h]
    exact indicator_le_self' (fun _ _ => zero_le_one) (x - center)
  have hTail := selected_tail_mean_le_of_heat_transport (F.filtration.le s) hE hEQ
    (hρm s ⟨le_rfl, hst.le⟩) hPm (hρ₁ s) (hρ₁ t) hb hm hmh hv hRadius
    ((hρP s ⟨le_rfl, hst.le⟩).and hInit) (hCE φTail hφTail ⟨1, hφTailB⟩)
  have hCut := selected_cutoff_pairing_lower (Q := Q₀) hPm (hρ₁ t) (hρP t ⟨hst.le, le_rfl⟩)
    hSurv hφ hφ₀ hφ₁ hPlateau (hFail.symm ▸ hBad) hTail
  have hGapMeas (ω : Ω) : Measurable (Z t ω) :=
    ((U.field_predictable.sub V.field_predictable).mono F.predictable_le le_rfl).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hPositive : ∀ᵐ ω ∂Q₀, 0 < M ω := by
    filter_upwards [hQ₀Q.ae_le (likelihood_density_pos_ae F.filtration hD htT hD₀ hDT),
      hQ₀P.ae_le (hDgap t ⟨hst.le, le_rfl⟩), hQ₀E] with ω hp he hw
    rw [he hw] at hp
    exact pos_of_mul_pos_right hp (hd₀ ω hw).le
  have hTestEq : (fun ω => Y ω / M ω) =ᵐ[Q₀] Surv.indicator (fun ω => ∫ x, φ x ∂ρ t ω) := by
    filter_upwards [hQ₀P.ae_le hUi.prod_right_ae, hQ₀P.ae_le hVi.prod_right_ae,
      hQ₀P.ae_le (hOrd t ⟨hst.le, le_rfl⟩), hPositive, hQ₀E] with ω hu hv ho hmω he
    by_cases hω : ω ∈ Surv
    · rw [show Y ω = _ from indicator_of_mem hω _, indicator_of_mem hω]
      exact (integral_normalizedGapMeasure he (hGapMeas ω) (hu.sub hv)
        (fun x => sub_nonneg.mpr (ho x)) hmω φ).symm
    · rw [show Y ω = 0 from indicator_of_notMem hω _, indicator_of_notMem hω, zero_div]
  rw [integral_congr_ae hTestEq, integral_indicator hSurv] at hTransfer
  exact (mul_le_mul_of_nonneg_left hCut hMmin.le).trans (hTransfer.trans_eq (integral_indicator hSurv))

end SBM
