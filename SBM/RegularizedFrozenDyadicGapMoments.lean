import SBM.RegularizedFrozenGapMeasureTransport
import SBM.ConditionalHeatInitialEvent
import SBM.DyadicGapMomentPrefix

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1550000 in
/-- The normalized quadratic gap averages of the actual ordered frozen
replays have the uniform dyadic prefix variance under the terminal
likelihood conditioned on the selected initial event. -/
theorem RegularizedReplayState.frozen_dyadic_gap_moment_prefix
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {a T A : ℝ} (ha : 0 < a)
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ r ∈ Icc a T, ∀ ω x, 0 ≤ U.field ω r x)
    (hPosV : ∀ r ∈ Icc a T, ∀ ω x, 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc a T, ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P) (hD₀ : ∀ r ω, 0 ≤ D r ω)
    (hDT : (∫ ω, D T ω ∂P) = 1)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E)
    (hEQ : likelihoodMeasure P (D T) E ≠ 0)
    {d : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hd : StronglyMeasurable[F.filtration a] d) (hdB : ∀ ω, ‖d ω‖ ≤ B)
    (hd₀ : ∀ ω ∈ E, 0 < d ω)
    (hDgap : ∀ r ∈ Icc a T, ∀ᵐ ω ∂P, ω ∈ E →
      D r ω = d ω * ∫ x, U.field ω r x - V.field ω r x)
    (N : ℕ) (τ h : ℕ → ℝ)
    (hτ : ∀ i, τ i ∈ Icc a T)
    (hPos : ∀ i ≤ N, 0 < h i)
    (hRatio : ∀ i ≤ N, ∀ j ≤ i, h i / h j = (1 / 2 : ℝ) ^ (i - j))
    (hScaleOrd : ∀ i ≤ N, ∀ j ≤ i, h i ≤ h j)
    (hLag : ∀ i ≤ N, ∀ j ≤ i, τ j - τ i = h j - h i)
    (c : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    let Q := likelihoodMeasure P (D T)
    let Q₀ := Q[|E]
    let ρ (i : ℕ) := normalizedGapMeasure (fun ω x => U.field ω (τ i) x - V.field ω (τ i) x) E
    (∀ᵐ ω ∂Q₀, Integrable (fun x => (x - c) ^ 4) (ρ N ω) ∧
      (∫ x, (x - c) ^ 4 ∂ρ N ω) ≤ C * h N ^ 2) →
    let R (i : ℕ) (ω : Ω) := (∫ x, (x - c) ^ 2 ∂ρ i ω) / h i
    (∀ i ≤ N, Measurable (R i) ∧ MemLp (R i) 2 Q₀ ∧
      (∀ᵐ ω ∂Q₀, Integrable (fun x => (x - c) ^ 4) (ρ i ω))) ∧
    (∀ i ≤ N, (∫ ω, R i ω ∂Q₀) ≤ 4 * C + 7) ∧
    ∀ n ≤ N + 1, (∫ ω, (∑ i ∈ Finset.range n, (R i ω - ∫ υ, R i υ ∂Q₀)) ^ 2 ∂Q₀)
      ≤ 5 * (4 * C + 6) * n := by
  intro Q Q₀ ρ hInit R
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hDT
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hAC : Q₀ ≪ Q := cond_absolutelyContinuous
  have hE₀ : ∀ᵐ ω ∂Q₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le a _ hE))
  have hPair (s t : ℝ) (hs : s ∈ Icc a T) (ht : t ∈ Icc a T) (hst : s < t) :=
    U.frozen_tilted_measure_condExp_heat hη hf hfI hBf V ha (ha.trans_le hs.1) hs.1 hst ht.2
      hSupU hSupV (fun r hr => hPosU r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩)
      (fun r hr => hPosV r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩)
      (fun r hr => hOrd r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩)
      hD hD₀ hDT (F.filtration.mono hs.1 _ hE) hB (hd.mono (F.filtration.mono hs.1)) hdB hd₀
      (fun r hr => hDgap r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩)
  have hρm (i : ℕ) : Measurable[F.filtration (τ i)] (ρ i) := by
    apply @measurable_normalizedGapMeasure Ω (F.filtration (τ i))
    · exact (F.measurable_predictable_section U.field_predictable (τ i)).sub
        (F.measurable_predictable_section V.field_predictable (τ i))
    · exact F.filtration.mono (hτ i).1 _ hE
  have hρP (i : ℕ) (_ : i ≤ N) : ∀ᵐ ω ∂Q₀, ρ i ω univ = 1 := by
    have hPos := likelihood_density_pos_ae F.filtration hD (hτ i).2 hD₀ hDT
    have hU := U.integrable_spatial_field hη hf hfI hBf (ha.trans_le (hτ i).1) hSupU (hPosU _ (hτ i))
    have hV := V.integrable_spatial_field hη hf hfI hBf (ha.trans_le (hτ i).1) hSupV (hPosV _ (hτ i))
    have hQP : Q₀ ≪ P := hAC.trans (withDensity_absolutelyContinuous _ _)
    filter_upwards [hAC.ae_le hPos, hQP.ae_le (hDgap _ (hτ i)), hQP.ae_le hU.prod_right_ae,
      hQP.ae_le hV.prod_right_ae, hQP.ae_le (hOrd _ (hτ i)), hE₀] with ω hp hg hui hvi ho he
    let g (x : ℝ) := U.field ω (τ i) x - V.field ω (τ i) x
    let ν := volume.withDensity (fun x => ENNReal.ofReal (g x))
    have hgP : 0 < ∫ x, g x := by rw [hg he] at hp; exact pos_of_mul_pos_right hp (hd₀ ω he).le
    have hgi : Integrable g := hui.sub hvi
    have hνm : ν univ ∈ Ioo 0 ∞ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun x => sub_nonneg.mpr (ho x))]
      exact ⟨ENNReal.ofReal_pos.mpr hgP, ENNReal.ofReal_lt_top⟩
    classical
    change (if ω ∈ E ∧ ν univ ∈ Ioo 0 ∞ then (ν univ)⁻¹ • ν else 0) univ = 1
    rw [if_pos ⟨he, hνm⟩, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hνm.1.ne' hνm.2.ne]
  have hρ₁ (i : ℕ) (ω : Ω) : ρ i ω univ ≤ 1 := normalizedGapMeasure_univ_le _ _ _
  have hObs (i : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x) {C : ℝ}
      (hφB : ∀ x, |φ x| ≤ C) :
      StronglyMeasurable[F.filtration (τ i)] (fun ω => ∫ x, φ x ∂ρ i ω) ∧
      Integrable (fun ω => ∫ x, φ x ∂ρ i ω) Q := by
    have he (ω : Ω) : (∫ x, φ x ∂ρ i ω) = (∫⁻ x, ENNReal.ofReal (φ x) ∂ρ i ω).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hφ₀) hφ.aestronglyMeasurable
    have hme : StronglyMeasurable[F.filtration (τ i)] (fun ω => ∫ x, φ x ∂ρ i ω) := by
      simp_rw [he]
      exact (((Measure.measurable_lintegral hφ.ennreal_ofReal).comp (hρm i)).ennreal_toReal).stronglyMeasurable
    have hC : 0 ≤ C := (abs_nonneg (φ 0)).trans (hφB 0)
    refine ⟨hme, (integrable_const C).mono' (hme.mono (F.filtration.le _)).aestronglyMeasurable ?_⟩
    refine ae_of_all _ fun ω => ?_
    letI : IsFiniteMeasure (ρ i ω) := ⟨(hρ₁ i ω).trans_lt ENNReal.one_lt_top⟩
    have hφi : Integrable φ (ρ i ω) := (integrable_const C).mono' hφ.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hφB x))
    rw [Real.norm_of_nonneg (integral_nonneg hφ₀)]
    refine (integral_mono hφi (integrable_const C) (fun x => (le_abs_self _).trans (hφB x))).trans ?_
    rw [integral_const, smul_eq_mul]
    have hr : (ρ i ω).real univ ≤ (1 : ℝ) := by
      simpa [measureReal_def] using (ENNReal.toReal_mono ENNReal.one_ne_top (hρ₁ i ω))
    exact mul_le_of_le_one_left hC hr
  refine dyadic_gap_moment_prefix N ρ (fun i => F.filtration (τ i))
    (fun i => F.filtration.le (τ i)) hρm hρ₁ hρP h hPos hRatio hScaleOrd ?_ c hC hInit
  intro i hi j hj φ hφ hφ₀ hBound
  obtain ⟨C₀, hφB⟩ := hBound
  have hτOrd : τ i ≤ τ j := by linarith [hLag i hi j hj, hScaleOrd i hi j hj]
  rcases eq_or_lt_of_le hτOrd with he | hlt
  · have hLag₀ : h j - h i = 0 := by rw [← hLag i hi j hj, he, sub_self]
    have heρ : ρ j = ρ i := by simp only [ρ, he]
    rw [heρ, hLag₀, show heatFlow φ 0 = φ from by funext x; simp [heatFlow]]
    exact (condExp_of_stronglyMeasurable (F.filtration.le (τ i)) (hObs i hφ hφ₀ hφB).1
      (integrable_cond_initial_event hEQ (hObs i hφ hφ₀ hφB).2)).eventuallyEq
  · let ψ := heatFlow φ (τ j - τ i)
    have hψm : Measurable ψ :=
      (measurable_heatFlow_pair hφ).comp (measurable_const.prodMk measurable_id)
    have hψ₀ (x : ℝ) : 0 ≤ ψ x := heatFlow_nonneg_of_nonneg hφ₀ _ _
    have hψB (x : ℝ) : |ψ x| ≤ C₀ := abs_heatFlow_le hφ hφB _ _
    have ht := (hPair _ _ (hτ i) (hτ j) hlt).2.2 φ hφ ⟨C₀, hφB⟩
    have hC := condExp_cond_event_of_condExp (F.filtration.le (τ i))
      (F.filtration.mono (hτ i).1 _ hE) hEQ
      (hObs j hφ hφ₀ hφB).2 (hObs i hψm hψ₀ hψB).2 (hObs i hψm hψ₀ hψB).1 ht
    simpa only [ψ, hLag i hi j hj] using hC

end SBM
