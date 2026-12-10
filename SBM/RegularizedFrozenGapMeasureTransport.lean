import SBM.RegularizedFrozenTiltedTransport
import SBM.CriticalTiltedLogTail
import SBM.NormalizedGapMeasure
import SBM.HeatMeasureMomentTransport

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1200000 in
/-- The actual normalized replay gap measures transport bounded tests
under terminal size bias and have unit mass on the selected event. -/
theorem RegularizedReplayState.frozen_tilted_measure_condExp_heat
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
    :
    let Q := likelihoodMeasure P (D T)
    let ρ (r : ℝ) := normalizedGapMeasure (fun ω x => U.field ω r x - V.field ω r x) E
    (∀ r ∈ Icc s t, Measurable[F.filtration r] (ρ r)) ∧
    (∀ r ∈ Icc s t, ∀ᵐ ω ∂Q, ω ∈ E → IsProbabilityMeasure (ρ r ω)) ∧
    ∀ (φ : ℝ → ℝ), Measurable φ → (∃ B : ℝ, ∀ x, |φ x| ≤ B) →
      Q[(fun ω => ∫ x, φ x ∂ρ t ω) | F.filtration s] =ᵐ[Q]
        fun ω => ∫ x, heatFlow φ (t - s) x ∂ρ s ω := by
  intro Q ρ
  let g (r : ℝ) (ω : Ω) (x : ℝ) := U.field ω r x - V.field ω r x
  have hgm (r : ℝ) : Measurable[(F.filtration r).prod (borel ℝ)] (fun p : Ω × ℝ => g r p.1 p.2) :=
    (F.measurable_predictable_section U.field_predictable r).sub
      (F.measurable_predictable_section V.field_predictable r)
  have hρm (r : ℝ) (hr : r ∈ Icc s t) : Measurable[F.filtration r] (ρ r) := by
    exact @measurable_normalizedGapMeasure Ω (F.filtration r) (g r) (hgm r) E
      (F.filtration.mono hr.1 _ hE)
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hSpatial (r : ℝ) (hr : r ∈ Icc s t) : ∀ᵐ ω ∂Q, Integrable (g r ω) ∧ ∀ x, 0 ≤ g r ω x := by
    have hU := U.integrable_spatial_field hη hf hfI hBf (hs.trans_le hr.1) hSupU (hPosU r hr)
    have hV := V.integrable_spatial_field hη hf hfI hBf (hs.trans_le hr.1) hSupV (hPosV r hr)
    filter_upwards [hac.ae_le hU.prod_right_ae, hac.ae_le hV.prod_right_ae, hac.ae_le (hOrd r hr)]
      with ω hu hv ho
    exact ⟨hu.sub hv, fun x => sub_nonneg.mpr (ho x)⟩
  have hMass (r : ℝ) (hr : r ∈ Icc s t) : ∀ᵐ ω ∂Q, ω ∈ E → 0 < ∫ x, g r ω x := by
    filter_upwards [likelihood_density_pos_ae F.filtration hD (hr.2.trans htT) hD₀ hDT,
      hac.ae_le (hDgap r hr)] with ω hp he hw
    rw [he hw] at hp
    exact pos_of_mul_pos_right hp (hd₀ ω hw).le
  have hDep (r : ℝ) (ω : Ω) : Measurable (g r ω) := by
    letI : MeasurableSpace Ω := F.filtration r
    exact (hgm r).comp (measurable_const.prodMk measurable_id)
  have hPair (r : ℝ) (hr : r ∈ Icc s t) (φ : ℝ → ℝ) :
      (fun ω => ∫ x, φ x ∂ρ r ω) =ᵐ[Q] E.indicator (fun ω => (∫ x, φ x * g r ω x) / ∫ x, g r ω x) := by
    filter_upwards [hSpatial r hr, hMass r hr] with ω hi hM
    by_cases he : ω ∈ E
    · rw [indicator_of_mem he]
      exact integral_normalizedGapMeasure he (hDep r ω) hi.1 hi.2 (hM he) φ
    · simp [ρ, normalizedGapMeasure, he]
  refine ⟨hρm, ?_, ?_⟩
  · intro r hr
    filter_upwards [hSpatial r hr, hMass r hr] with ω hi hM he
    let ν := volume.withDensity (fun x => ENNReal.ofReal (g r ω x))
    have hv : ν univ = ENNReal.ofReal (∫ x, g r ω x) := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hi.1 (ae_of_all _ hi.2)]
    have hn : ν univ ∈ Ioo 0 ∞ := by
      rw [hv]
      exact ⟨ENNReal.ofReal_pos.mpr (hM he), ENNReal.ofReal_lt_top⟩
    constructor
    change (if ω ∈ E ∧ ν univ ∈ Ioo 0 ∞ then (ν univ)⁻¹ • ν else 0) univ = 1
    rw [if_pos ⟨he, hn⟩, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hn.1.ne' hn.2.ne]
  · intro φ hφ hB
    obtain ⟨B, hB⟩ := hB
    have hTest := U.frozen_tilted_condExp_heat hη hf hfI hBf V ha hs has hst htT hSupU hSupV
      hPosU hPosV hOrd hD hD₀ hDT hE hR hd hdB hd₀ hDgap hφ hB
    exact (condExp_congr_ae (hPair t ⟨hst.le, le_rfl⟩ φ)).trans
      (hTest.trans (hPair s ⟨le_rfl, hst.le⟩ (heatFlow φ (t - s))).symm)

end SBM
