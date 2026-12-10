import SBM.ConditionalHeatInitialEvent
import SBM.SelectionAnnularHeat
import SBM.Duhamel
import SBM.FrozenParabolicAbsorption

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

open SelectionScreenedVariance

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Bounded nonnegative tests integrated against a measurable
subprobability-valued field are measurable and integrable. -/
theorem integrable_bounded_subprobability_test {Q : Measure Ω} [IsFiniteMeasure Q]
    {ρ : Ω → Measure ℝ} (hρ : Measurable ρ) (hρ₁ : ∀ ω, ρ ω univ ≤ 1)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x)
    {B : ℝ} (hB : ∀ x, φ x ≤ B) :
    Measurable (fun ω => ∫ x, φ x ∂ρ ω) ∧ Integrable (fun ω => ∫ x, φ x ∂ρ ω) Q := by
  have he (ω : Ω) : (∫ x, φ x ∂ρ ω) = (∫⁻ x, ENNReal.ofReal (φ x) ∂ρ ω).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hφ₀) hφ.aestronglyMeasurable
  have hMeas : Measurable (fun ω => ∫ x, φ x ∂ρ ω) := by
    simp_rw [he]
    exact ((Measure.measurable_lintegral hφ.ennreal_ofReal).comp hρ).ennreal_toReal
  refine ⟨hMeas, (integrable_const B).mono' hMeas.aestronglyMeasurable ?_⟩
  exact ae_of_all _ fun ω => by
    letI : IsFiniteMeasure (ρ ω) := ⟨(hρ₁ ω).trans_lt ENNReal.one_lt_top⟩
    have hφi : Integrable φ (ρ ω) := (integrable_const B).mono' hφ.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hφ₀ x)]; exact hB x)
    rw [Real.norm_of_nonneg (integral_nonneg hφ₀)]
    refine (integral_mono hφi (integrable_const B) hB).trans ?_
    rw [integral_const, smul_eq_mul]
    have hm : (ρ ω).real univ ≤ (1 : ℝ) := by
      simpa [measureReal_def] using (ENNReal.toReal_mono ENNReal.one_ne_top (hρ₁ ω))
    exact mul_le_of_le_one_left ((hφ₀ 0).trans (hB 0)) hm

private theorem heat_transport_centered_tail_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {b m h v R L center : ℝ} (hb : 0 < b) (hm : 0 < m) (hmh : m ≤ h)
    (hv : v ≤ h) (hR : 0 < R)
    (hi : Integrable (fun x => Real.exp (b * (x - center) ^ 2 / m)) ρ)
    (hL : (∫ x, Real.exp (b * (x - center) ^ 2 / m) ∂ρ) ≤ L) :
    (∫ x, heatFlow (fun y => SelectionAnnularHeat.tailTest R (y - center)) v x ∂ρ) ≤
      (L + Real.sqrt 2) * Real.exp (-(min (b / 4) (1 / 16) * R ^ 2) / h) := by
  let S (x : ℝ) := x - center
  have hS : Measurable S := measurable_id.sub_const center
  let ρ' := ρ.map S
  letI : IsProbabilityMeasure ρ' := Measure.isProbabilityMeasure_map hS.aemeasurable
  let e (x : ℝ) := Real.exp (b * x ^ 2 / m)
  have he : Measurable e :=
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).div_const _)).measurable
  have hi' : Integrable e ρ' :=
    (integrable_map_measure he.aestronglyMeasurable hS.aemeasurable).2 hi
  have hL' : (∫ x, e x ∂ρ') ≤ L :=
    (integral_map hS.aemeasurable he.aestronglyMeasurable).trans_le hL
  let J := heatFlow (SelectionAnnularHeat.tailTest R) v
  have hJ : Measurable J :=
    (measurable_heatFlow_pair (SelectionAnnularHeat.measurable_tailTest R)).comp
      (measurable_const.prodMk measurable_id)
  calc
    _ = ∫ x, J (S x) ∂ρ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      have heq : (fun z => SelectionAnnularHeat.tailTest R (center + z - center)) =
          SelectionAnnularHeat.tailTest R := by simp only [add_sub_cancel_left]
      simpa only [heq, add_sub_cancel] using
        (heatFlow_translate (fun y => SelectionAnnularHeat.tailTest R (y - center)) center v (x - center)).symm
    _ = ∫ x, J x ∂ρ' := (integral_map hS.aemeasurable hJ.aestronglyMeasurable).symm
    _ ≤ _ := SelectionAnnularHeat.heat_transport_tail_le hb hm hmh hv hR hi' hL'

/-- Exact heat transport of the normalized frozen gap gives a mean
Gaussian tail under the selected law. The initial normalized law may
be random and only needs the uniform incoming exponential screen. -/
theorem selected_tail_mean_le_of_heat_transport
    {Q : Measure Ω} [IsProbabilityMeasure Q] {ma : MeasurableSpace Ω} (hma : ma ≤ mΩ)
    {E : Set Ω} (hE : MeasurableSet[ma] E) (hEQ : Q E ≠ 0)
    {ρ₀ ρ : Ω → Measure ℝ} (hρ₀ : Measurable[ma] ρ₀) (hρ : @Measurable Ω (Measure ℝ) mΩ _ ρ)
    (hρ₀₁ : ∀ ω, ρ₀ ω univ ≤ 1) (hρ₁ : ∀ ω, ρ ω univ ≤ 1)
    {b m h v R L center : ℝ} (hb : 0 < b) (hm : 0 < m) (hmh : m ≤ h) (hv : v ≤ h) (hR : 0 < R)
    (hInit : ∀ᵐ ω ∂Q[|E], IsProbabilityMeasure (ρ₀ ω) ∧
      Integrable (fun x => Real.exp (b * (x - center) ^ 2 / m)) (ρ₀ ω) ∧
      (∫ x, Real.exp (b * (x - center) ^ 2 / m) ∂ρ₀ ω) ≤ L)
    (hCE : Q[(fun ω => ∫ x, SelectionAnnularHeat.tailTest R (x - center) ∂ρ ω) | ma] =ᵐ[Q]
      fun ω => ∫ x, heatFlow (fun y => SelectionAnnularHeat.tailTest R (y - center)) v x ∂ρ₀ ω) :
    let Q₀ := Q[|E]
    (∫ ω, ∫ x, SelectionAnnularHeat.tailTest R (x - center) ∂ρ ω ∂Q₀) ≤
      (L + Real.sqrt 2) * Real.exp (-(min (b / 4) (1 / 16) * R ^ 2) / h) := by
  intro Q₀
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  let φ (x : ℝ) := SelectionAnnularHeat.tailTest R (x - center)
  let ψ := heatFlow φ v
  have hφ : Measurable φ := (SelectionAnnularHeat.measurable_tailTest R).comp (measurable_id.sub_const center)
  have hφ₀ (x : ℝ) : 0 ≤ φ x := indicator_nonneg (fun _ _ => zero_le_one) (x - center)
  have hφ₁ (x : ℝ) : φ x ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) (x - center)
  have hψ : Measurable ψ :=
    (measurable_heatFlow_pair hφ).comp (measurable_const.prodMk measurable_id)
  have hψ₀ (x : ℝ) : 0 ≤ ψ x := heatFlow_nonneg_of_nonneg hφ₀ _ _
  have hψ₁ (x : ℝ) : ψ x ≤ 1 :=
    (le_abs_self _).trans (abs_heatFlow_le hφ (fun y => (abs_of_nonneg (hφ₀ y)).trans_le (hφ₁ y)) v x)
  have hXm := integrable_bounded_subprobability_test (Q := Q) hρ hρ₁ hφ hφ₀ hφ₁
  have hYi := integrable_bounded_subprobability_test (Q := Q) (hρ₀.mono hma le_rfl) hρ₀₁ hψ hψ₀ hψ₁
  let Y (ω : Ω) := ∫ x, ψ x ∂ρ₀ ω
  have hYm : StronglyMeasurable[ma] Y := by
    have he (ω : Ω) : Y ω = (∫⁻ x, ENNReal.ofReal (ψ x) ∂ρ₀ ω).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hψ₀) hψ.aestronglyMeasurable
    rw [funext he]
    exact (((Measure.measurable_lintegral hψ.ennreal_ofReal).comp hρ₀).ennreal_toReal).stronglyMeasurable
  have hCE₀ := condExp_cond_event_of_condExp hma hE hEQ hXm.2 hYi.2 hYm hCE
  rw [← integral_condExp hma, integral_congr_ae hCE₀]
  have hBound : ∀ᵐ ω ∂Q₀, Y ω ≤
      (L + Real.sqrt 2) * Real.exp (-(min (b / 4) (1 / 16) * R ^ 2) / h) := by
    filter_upwards [hInit] with ω hw
    letI := hw.1
    exact heat_transport_centered_tail_le hb hm hmh hv hR hw.2.1 hw.2.2
  have hi := integral_mono_ae (integrable_cond_initial_event hEQ hYi.2) (integrable_const _) hBound
  simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hi

end SBM
