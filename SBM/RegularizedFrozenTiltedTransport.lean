import SBM.RegularizedFrozenTestTransport
import SBM.RegularizedGapHeatTransport

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

open private integrable_spatialTest_mul abs_integral_spatialTest_le from SBM.RegularizedGapHeatTransport

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1350000 in
/-- The actual frozen spatial gap, normalized by its total mass, has
the conditional heat transport on the selected event under terminal
gap size bias. The start weight is carried by the same density. -/
theorem RegularizedReplayState.frozen_tilted_condExp_heat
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
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    let Q := likelihoodMeasure P (D T)
    let g (ω : Ω) (r x : ℝ) := U.field ω r x - V.field ω r x
    Q[E.indicator (fun ω => (∫ x, φ x * g ω t x) / ∫ x, g ω t x) | F.filtration s] =ᵐ[Q]
      E.indicator (fun ω => (∫ x, heatFlow φ (t - s) x * g ω s x) / ∫ x, g ω s x) := by
  intro Q g
  let d₀ := E.indicator d
  let ψ := heatFlow φ (t - s)
  let Y (r : ℝ) (v : ℝ → ℝ) (ω : Ω) := ∫ x, v x * g ω r x
  let M (r : ℝ) (ω : Ω) := ∫ x, g ω r x
  have hψ : Measurable ψ := (measurable_heatFlow_pair hφ).comp (measurable_const.prodMk measurable_id)
  have hψB (x : ℝ) : |ψ x| ≤ B := abs_heatFlow_le hφ hB _ _
  have hdm : StronglyMeasurable[F.filtration s] d₀ := (hd.measurable.indicator hE).stronglyMeasurable
  have hdm' : Measurable d₀ := (hdm.mono (F.filtration.le s)).measurable
  have hBound (ω : Ω) : ‖d₀ ω‖ ≤ R := by
    by_cases he : ω ∈ E
    · simpa only [d₀, indicator_of_mem he] using hdB ω
    · simp [d₀, he, hR]
  have hs₀ : s ∈ Icc s t := ⟨le_rfl, hst.le⟩
  have ht₀ : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  have hi (r : ℝ) (hr : r ∈ Icc s t) :
      Integrable (fun p : Ω × ℝ => U.field p.1 r p.2) (P.prod volume) ∧
      Integrable (fun p : Ω × ℝ => V.field p.1 r p.2) (P.prod volume) :=
    ⟨U.integrable_spatial_field hη hf hfI hBf (hs.trans_le hr.1) hSupU (hPosU r hr),
      V.integrable_spatial_field hη hf hfI hBf (hs.trans_le hr.1) hSupV (hPosV r hr)⟩
  have hYI (r : ℝ) (hr : r ∈ Icc s t) {v : ℝ → ℝ} (hv : Measurable v)
      (hvB : ∀ x, |v x| ≤ B) : Integrable (Y r v) P :=
    (integrable_spatialTest_mul ((hi r hr).1.sub (hi r hr).2) hv hvB).integral_prod_left
  have hYm (r : ℝ) {v : ℝ → ℝ} (hv : Measurable v) :
      StronglyMeasurable[F.filtration r] (Y r v) := by
    have hU := F.measurable_predictable_section U.field_predictable r
    have hV := F.measurable_predictable_section V.field_predictable r
    letI : MeasurableSpace Ω := F.filtration r
    exact (((hv.comp measurable_snd).mul (hU.sub hV)).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable.stronglyMeasurable
  have hSplit (r : ℝ) (hr : r ∈ Icc s t) {v : ℝ → ℝ} (hv : Measurable v)
      (hvB : ∀ x, |v x| ≤ B) :
      Y r v =ᵐ[P] (fun ω => ∫ x, v x * U.field ω r x) - fun ω => ∫ x, v x * V.field ω r x := by
    filter_upwards [(integrable_spatialTest_mul (hi r hr).1 hv hvB).prod_right_ae,
      (integrable_spatialTest_mul (hi r hr).2 hv hvB).prod_right_ae] with ω hU hV
    change (∫ x, v x * (U.field ω r x - V.field ω r x)) = _
    simp_rw [mul_sub]
    exact integral_sub hU hV
  have hCutU (ω : Ω) (r x : ℝ) (hr : a < r) : U.control ω r x = 0 :=
    hSupU ω r x (ha.trans hr) (fun h => hr.not_ge h.1.2)
  have hCutV (ω : Ω) (r x : ℝ) (hr : a < r) : V.control ω r x = 0 :=
    hSupV ω r x (ha.trans hr) (fun h => hr.not_ge h.1.2)
  have hUn := U.condExp_spatial_test_after_freeze hη hf hfI hBf hs has hst hCutU hSupU
    (hPosU s hs₀) (hPosU t ht₀) hφ hB
  have hVn := V.condExp_spatial_test_after_freeze hη hf hfI hBf hs has hst hCutV hSupV
    (hPosV s hs₀) (hPosV t ht₀) hφ hB
  have hCE : P[Y t φ | F.filtration s] =ᵐ[P] Y s ψ := by
    refine (condExp_congr_ae (hSplit t ht₀ hφ hB)).trans ?_
    have he := condExp_sub (integrable_spatialTest_mul (hi t ht₀).1 hφ hB).integral_prod_left
      (integrable_spatialTest_mul (hi t ht₀).2 hφ hB).integral_prod_left (F.filtration s)
    filter_upwards [he, hUn, hVn, hSplit s hs₀ hψ hψB] with ω h₁ hu hv h₂
    rw [h₁, Pi.sub_apply, hu, hv]
    exact h₂.symm
  have hWt : Integrable (d₀ * Y t φ) P := (hYI t ht₀ hφ hB).bdd_mul hdm'.aestronglyMeasurable ⟨R, hBound⟩
  have hWC : P[d₀ * Y t φ | F.filtration s] =ᵐ[P] d₀ * Y s ψ :=
    (condExp_mul_of_stronglyMeasurable_left hdm hWt (hYI t ht₀ hφ hB)).trans
      (hCE.mono fun ω h => congrArg (fun x => d₀ ω * x) h)
  have hGap (r : ℝ) (hr : r ∈ Icc s t) {v : ℝ → ℝ} (hvB : ∀ x, |v x| ≤ B) :
      ∀ᵐ ω ∂P, |(d₀ * Y r v) ω| ≤ B * D r ω := by
    filter_upwards [(hi r hr).1.prod_right_ae, (hi r hr).2.prod_right_ae, hDgap r hr,
      hOrd r hr] with ω hu hv hDω hOrdω
    by_cases he : ω ∈ E
    · rw [Pi.mul_apply, abs_mul, show d₀ ω = d ω from indicator_of_mem he _,
        abs_of_nonneg (hd₀ ω he).le, hDω he, mul_left_comm B]
      exact mul_le_mul_of_nonneg_left
        (abs_integral_spatialTest_le (hu.sub hv) (fun x => sub_nonneg.mpr (hOrdω x)) hvB) (hd₀ ω he).le
    · simp [d₀, he, mul_nonneg ((abs_nonneg (φ 0)).trans (hB 0)) (hD₀ r ω)]
  have hResult := condExp_likelihoodMeasure_ratio_ae F.filtration hD hst.le htT hD₀ hDT
    ((hdm.mono (F.filtration.mono hst.le)).mul (hYm t hφ)) (hdm.mul (hYm s hψ))
    ((abs_nonneg (φ 0)).trans (hB 0)) (hGap t ht₀ hB) (hGap s hs₀ hψB) hWC
  have hConv (r : ℝ) (hr : r ∈ Icc s t) (v : ℝ → ℝ) :
      (fun ω => (d₀ * Y r v) ω / D r ω) =ᵐ[Q] E.indicator (fun ω => Y r v ω / M r ω) := by
    have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [hac.ae_le (hDgap r hr)] with ω he
    by_cases hω : ω ∈ E
    · rw [Pi.mul_apply, show d₀ ω = d ω from indicator_of_mem hω _, indicator_of_mem hω,
        he hω, mul_div_mul_left _ _ (hd₀ ω hω).ne']
    · simp [d₀, hω]
  exact (condExp_congr_ae (hConv t ht₀ φ).symm).trans (hResult.trans (hConv s hs₀ ψ))

end SBM
