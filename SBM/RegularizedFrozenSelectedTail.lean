import SBM.RegularizedFrozenGapMeasureTransport
import SBM.FrozenSelectedTailTransport

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2200000 in
/-- The normalized gap of the actual ordered frozen solutions has the
selected-law Gaussian tail inherited from the initial screened gap. -/
theorem RegularizedReplayState.frozen_selected_normalized_tail_le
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

    (hEQ : likelihoodMeasure P (D T) E ≠ 0)
    {b m h R L center : ℝ} (hb : 0 < b) (hm : 0 < m) (hmh : m ≤ h) (hv : t - s ≤ h)
    (hR' : 0 < R) :
    let Q := likelihoodMeasure P (D T)
    let Q₀ := Q[|E]
    let Z (r : ℝ) (ω : Ω) (x : ℝ) := U.field ω r x - V.field ω r x
    let ρ (r : ℝ) := normalizedGapMeasure (Z r) E
    (∀ᵐ ω ∂Q₀, Integrable (fun x => Real.exp (b * (x - center) ^ 2 / m)) (ρ s ω) ∧
      (∫ x, Real.exp (b * (x - center) ^ 2 / m) ∂ρ s ω) ≤ L) →
    (∫ ω, (∫ x in {x : ℝ | R < |x - center|}, Z t ω x / (∫ y, Z t ω y)) ∂Q₀) ≤
      (L + Real.sqrt 2) * Real.exp (-(min (b / 4) (1 / 16) * R ^ 2) / h) := by
  intro Q Q₀ Z ρ hInit
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability (hD.integrable T)
    (ae_of_all _ (hD₀ T)) hDT
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hQ₀Q : Q₀ ≪ Q := cond_absolutelyContinuous
  have hQ₀P : Q₀ ≪ P := hQ₀Q.trans (withDensity_absolutelyContinuous _ _)
  have hE₀ : ∀ᵐ ω ∂Q₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le s _ hE))
  obtain ⟨hRm, hRP, hCE⟩ := U.frozen_tilted_measure_condExp_heat hη hf hfI hBf V ha hs has
    hst htT hSupU hSupV hPosU hPosV hOrd hD hD₀ hDT hE hR hd hdB hd₀ hDgap
  have hρs {r : ℝ} (hr : r ∈ Icc s t) : ∀ᵐ ω ∂Q₀, IsProbabilityMeasure (ρ r ω) := by
    filter_upwards [hQ₀Q.ae_le (hRP r hr), hE₀] with ω hp hw
    exact hp hw
  have hρ₁ (r : ℝ) (ω : Ω) : ρ r ω univ ≤ 1 := normalizedGapMeasure_univ_le _ _ _
  let φ (x : ℝ) := SelectionAnnularHeat.tailTest R (x - center)
  have hφ : Measurable φ := (SelectionAnnularHeat.measurable_tailTest R).comp (measurable_id.sub_const center)
  have hφB (x : ℝ) : |φ x| ≤ 1 := by
    have h : 0 ≤ φ x := indicator_nonneg (fun _ _ => zero_le_one) (x - center)
    rw [abs_of_nonneg h]
    exact indicator_le_self' (fun _ _ => zero_le_one) (x - center)
  have hTail := selected_tail_mean_le_of_heat_transport (F.filtration.le s) hE hEQ
    (hRm s ⟨le_rfl, hst.le⟩) ((hRm t ⟨hst.le, le_rfl⟩).mono (F.filtration.le t) le_rfl)
    (hρ₁ s) (hρ₁ t) hb hm hmh hv hR' ((hρs ⟨le_rfl, hst.le⟩).and hInit)
    (hCE φ hφ ⟨1, hφB⟩)
  have hU := U.integrable_spatial_field hη hf hfI hBf (hs.trans_le hst.le)
    hSupU (hPosU t ⟨hst.le, le_rfl⟩)
  have hV := V.integrable_spatial_field hη hf hfI hBf (hs.trans_le hst.le)
    hSupV (hPosV t ⟨hst.le, le_rfl⟩)
  have hZm (ω : Ω) : Measurable (Z t ω) :=
    ((U.field_predictable.sub V.field_predictable).mono F.predictable_le le_rfl).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hM : ∀ᵐ ω ∂Q₀, 0 < ∫ x, Z t ω x := by
    filter_upwards [hQ₀Q.ae_le (likelihood_density_pos_ae F.filtration hD htT hD₀ hDT),
      hQ₀P.ae_le (hDgap t ⟨hst.le, le_rfl⟩), hE₀] with ω hp he hw
    rw [he hw] at hp
    exact pos_of_mul_pos_right hp (hd₀ ω hw).le
  refine le_trans ?_ hTail
  have hTailEq : ∀ᵐ ω ∂Q₀,
      (∫ x, φ x ∂ρ t ω) = (∫ x in {x : ℝ | R ≤ |x - center|}, Z t ω x) / (∫ y, Z t ω y) := by
    filter_upwards [hQ₀P.ae_le hU.prod_right_ae, hQ₀P.ae_le hV.prod_right_ae,
      hQ₀P.ae_le (hOrd t ⟨hst.le, le_rfl⟩), hM, hE₀] with ω hu hv ho hmω hEω
    rw [show (∫ x, φ x ∂ρ t ω) = (∫ x, φ x * Z t ω x) / (∫ x, Z t ω x) from
      integral_normalizedGapMeasure hEω (hZm ω) (hu.sub hv) (fun x => sub_nonneg.mpr (ho x)) hmω φ]
    congr 1
    have hSet : MeasurableSet {x : ℝ | R ≤ |x - center|} :=
      measurableSet_le measurable_const ((measurable_id.sub_const center).abs)
    rw [← integral_indicator hSet]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change φ x * Z t ω x = {x : ℝ | R ≤ |x - center|}.indicator (Z t ω) x
      by_cases hx : x ∈ {x : ℝ | R ≤ |x - center|}
      · rw [show φ x = 1 from indicator_of_mem (show x - center ∈ {v : ℝ | R ≤ |v|} from hx) _, indicator_of_mem hx, one_mul]
      · rw [show φ x = 0 from indicator_of_notMem (show x - center ∉ {v : ℝ | R ≤ |v|} from hx) _, indicator_of_notMem hx, zero_mul]
  have hMeas : Measurable (fun ω => (∫ x in {x : ℝ | R < |x - center|}, Z t ω x) / (∫ x, Z t ω x)) := by
    have hProd : Measurable (fun p : Ω × ℝ => Z t p.1 p.2) :=
      ((U.field_predictable.sub V.field_predictable).mono F.predictable_le le_rfl).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    exact hProd.stronglyMeasurable.integral_prod_right'.measurable.div
      hProd.stronglyMeasurable.integral_prod_right'.measurable
  have hUpper : ∀ᵐ ω ∂Q₀, 0 ≤ (∫ x in {x : ℝ | R < |x - center|}, Z t ω x) / (∫ y, Z t ω y) ∧
      (∫ x in {x : ℝ | R < |x - center|}, Z t ω x) / (∫ y, Z t ω y) ≤ ∫ x, φ x ∂ρ t ω := by
    filter_upwards [hQ₀P.ae_le hU.prod_right_ae, hQ₀P.ae_le hV.prod_right_ae,
      hQ₀P.ae_le (hOrd t ⟨hst.le, le_rfl⟩), hM, hTailEq] with ω hu hv ho hmω he
    have h₀ := ae_of_all (volume : Measure ℝ) fun x => sub_nonneg.mpr (ho x)
    refine ⟨div_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae h₀)) hmω.le, ?_⟩
    rw [he]
    exact div_le_div_of_nonneg_right
      (setIntegral_mono_set (hu.sub hv).integrableOn (ae_restrict_of_ae h₀)
        (show {x : ℝ | R < |x - center|} ⊆ {x : ℝ | R ≤ |x - center|} from fun x hx => show R ≤ |x - center| from le_of_lt hx).eventuallyLE) hmω.le
  have hPairI := (integrable_bounded_subprobability_test (Q := Q₀)
    ((hRm t ⟨hst.le, le_rfl⟩).mono (F.filtration.le t) le_rfl) (hρ₁ t) hφ
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) (x - center)) (fun x => (le_abs_self _).trans (hφB x))).2
  have hLhsI := hPairI.mono' hMeas.aestronglyMeasurable (hUpper.mono fun _ hw =>
    (Real.norm_of_nonneg hw.1).trans_le hw.2)
  have hMAct := integral_mono_ae hLhsI hPairI (hUpper.mono fun _ hw => hw.2)
  simpa only [integral_div] using hMAct

end SBM
