import SBM.SelectedRandomGapLocalization
import SBM.RegularizedSelectedInitialMass
import SBM.SelectedInitialGoodEvent

open MeasureTheory ProbabilityTheory Filter Set
open SBM.SelectionInitialLocalization
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 3000000 in
/-- The ordered frozen fields have the archived good initial event
from their actual signed source primitive and terminal lower screen. -/
theorem PrescribedRegularizedMildOn.selected_frozen_good_event
    {η s m : ℝ} (hη : 0 ≤ η) (hs : 0 < s) (hm : 0 < m)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c u v : Field Ω} (Up : PrescribedRegularizedMildOn W η (s+m) f b u)
    (Lo : PrescribedRegularizedMildOn W η (s+m) f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hbi : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hci : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    (hPosU : ∀ t ∈ Ioc 0 (s+m), ∀ x, ∀ᵐ ω ∂P, 0 ≤ u ω t x)
    (hPosV : ∀ t ∈ Ioc 0 (s+m), ∀ x, ∀ᵐ ω ∂P, 0 ≤ v ω t x)
    (hOrd : ∀ r ∈ Icc s (s+m), ∀ᵐ ω ∂P, ∀ᵐ x : ℝ, v ω r x ≤ u ω r x)
    {E : Set Ω} (hE : MeasurableSet[F.filtration s] E) (hEP : P E ≠ 0)
    {β p B cutoff : ℝ} (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 8) (hp : 0 < p) (hB : 0 ≤ B)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X) {R : ℝ} (hRX : ∀ ω, |X ω| ≤ R)
    {Y : Ω → ℝ} (hY : Measurable[F.filtration (s+m)] Y)
    (hYi : Integrable Y P[|E]) (hY₀ : 0 ≤ᵐ[P[|E]] Y) (hYBound : (∫ ω, Y ω ∂P[|E]) ≤ B)
    (hCutT : 4 * (2 * Real.exp β * localizationConstant β + 1) / ((p / 2) ^ 2 / 12) ≤ cutoff)
    (hCutY : 4 * (B + 1) / ((p / 2) ^ 2 / 12) ≤ cutoff) :
    let Q := P[|E]
    let t := s+m
    let S (z : Ω × SpaceTime) := b z.1 z.2.1 z.2.2 - c z.1 z.2.1 z.2.2
    let primitive (r : ℝ) (ω : Ω) := ∫ w in s..r, ∫ x, S (ω,w,x)
    let M (ω : Ω) := ∫ x, u ω t x - v ω t x
    let T (ω : Ω) := (∫ x, (u ω t x - v ω t x) * gapWeight (β/2) (4*m) (X ω) x) / m
    (∀ᵐ ω ∂Q, ∀ᵐ x : ℝ, u ω s x = v ω s x) →
    (∀ r ∈ Icc s t, ∀ᵐ ω ∂Q, 0 ≤ primitive r ω ∧ primitive r ω ≤ 2*m) →
    p*m ≤ (∫ ω, primitive t ω ∂Q) →
    (∀ᵐ z ∂Q.prod ((volume.restrict (Ioc s t)).prod volume),
      2 * Real.sqrt m < |z.2.2-X z.1| → S z = 0) →
    (∀ᵐ ω ∂Q, (∫ z in Ioc s t ×ˢ (univ : Set ℝ), |S (ω,z)| ∂intensity) ≤ 2*m) →
    let G := E ∩ {ω | (p/2)*m ≤ M ω ∧ M ω ≤ cutoff*m ∧ T ω ≤ cutoff ∧ Y ω ≤ cutoff}
    MeasurableSet[F.filtration t] G ∧ (p^2/96) * P.real E ≤ P.real G ∧
      (∀ᵐ ω ∂Q, Integrable (fun x => (u ω t x - v ω t x) * gapWeight (β/2) (4*m) (X ω) x)) := by
  intro Q t S primitive M T hAgree hBudget hMean hSupp hVar G
  have hst : s ≤ t := le_add_of_nonneg_right hm.le
  have ht : 0 < t := hs.trans_le hst
  have hPosU' := hPosU t ⟨ht,le_rfl⟩
  have hPosV' := hPosV t ⟨ht,le_rfl⟩
  have hOrd' := hOrd t ⟨hst,le_rfl⟩
  obtain ⟨hM₂, hM₁, hMbd⟩ := Up.selected_initial_gap_mass_moments hη hs hm hf hfI Lo
    hb hc hbi hci hPosU hPosV hOrd hE hEP hAgree hBudget hMean
  obtain ⟨hTi, hTb, hWi⟩ := Up.selected_random_exponential_gap_bound hη hs hm hf hfI Lo
    hb hc hbi hci hE hEP hβ₀ hβ hX hRX hPosU' hPosV' hOrd' hSupp hAgree hVar
  have hTi' : Integrable T Q := hTi.div_const _
  have hTb' : (∫ ω, T ω ∂Q) ≤ 2 * Real.exp β * localizationConstant β := by
    dsimp only [T]
    rw [integral_div, div_le_iff₀ hm]
    exact hTb.trans_eq (by ring)
  let z (p : Ω × ℝ) := u p.1 t p.2 - v p.1 t p.2
  have hZm : @Measurable (Ω × ℝ) ℝ ((F.filtration t).prod (borel ℝ)) _ z :=
    (F.measurable_predictable_section Up.predictable t).sub (F.measurable_predictable_section Lo.predictable t)
  have hMm : @Measurable Ω ℝ (F.filtration t) _ M := by
    letI : MeasurableSpace Ω := F.filtration t
    exact hZm.stronglyMeasurable.integral_prod_right'.measurable
  have hX' : @Measurable Ω ℝ (F.filtration t) _ X := hX.mono (F.filtration.mono hst) le_rfl
  have hTm : @Measurable Ω ℝ (F.filtration t) _ T := by
    letI : MeasurableSpace Ω := F.filtration t
    have hG : Measurable (fun p : Ω × ℝ => gapWeight (β/2) (4*m) (X p.1) p.2) :=
      (((((measurable_snd.sub (hX'.comp measurable_fst)).pow_const 2).const_mul (β/2)).div_const (4*m)).exp)
    exact ((hZm.mul hG).stronglyMeasurable.integral_prod_right'.measurable).div_const m
  have hZ : Integrable z (P.prod volume) :=
    (Up.integrable_and_integral_spatial_field ht le_rfl hf hfI hb hbi hPosU').1.sub
      (Lo.integrable_and_integral_spatial_field ht le_rfl hf hfI hc hci hPosV').1
  have hQ : Q ≪ P := cond_absolutelyContinuous
  have hOrderQ : ∀ᵐ ω ∂Q, ∀ᵐ x : ℝ, v ω t x ≤ u ω t x := hQ.ae_le hOrd'
  have hMpos : 0 ≤ᵐ[Q] M := hOrderQ.mono fun ω ho =>
    integral_nonneg_of_ae (ho.mono fun _ hh => sub_nonneg.mpr hh)
  have hCompare : ∀ᵐ ω ∂Q, M ω / m ≤ T ω := by
    filter_upwards [hOrderQ, hQ.ae_le hZ.prod_right_ae, hWi] with ω ho hzi hwi
    apply div_le_div_of_nonneg_right _ hm.le
    refine integral_mono_ae hzi hwi ?_
    filter_upwards [ho] with x hx
    change u ω t x - v ω t x ≤ (u ω t x - v ω t x) * gapWeight (β/2) (4*m) (X ω) x
    have hw : 1 ≤ gapWeight (β/2) (4*m) (X ω) x := by
      unfold gapWeight
      exact Real.one_le_exp (by positivity)
    exact le_mul_of_one_le_right (sub_nonneg.mpr hx) hw
  have hTpos : 0 ≤ᵐ[Q] T := by
    filter_upwards [hMpos,hCompare] with ω hM hT
    exact (div_nonneg hM hm.le).trans hT
  have hTconst : 0 ≤ 2 * Real.exp β * localizationConstant β := by
    unfold localizationConstant
    positivity
  have hGood := selected_goodInitialEvent_of_mass_moments (F.filtration.le t)
    (F.filtration.mono hst _ hE) hEP hMm hTm hY hm hp hTconst hB
    hM₂ hMpos hM₁ hMbd hTi' hYi hTpos hY₀ hTb' hYBound hCompare hCutT hCutY
  exact ⟨hGood.1, hGood.2, hWi⟩

end SBM
