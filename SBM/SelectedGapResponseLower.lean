import SBM.FrozenSelectedTailTransport
import SBM.FrozenSelectedDensityCancellation
import SBM.SelectionLaterResponseBounds

open Filter MeasureTheory Set

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- On survival, a cutoff equal to one on the inner interval
retains the normalized mass up to the survival loss and the mean tail. -/
theorem selected_cutoff_pairing_lower
    {ρ : Ω → Measure ℝ} (hρ : @Measurable Ω (Measure ℝ) mΩ _ ρ)
    (hρ₁ : ∀ ω, ρ ω univ ≤ 1) (hρP : ∀ᵐ ω ∂Q, IsProbabilityMeasure (ρ ω))
    {E : Set Ω} (hE : MeasurableSet E) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    {r δ ε center : ℝ} (hPlateau : ∀ x, |x - center| < r → φ x = 1)
    (hBad : Q.real Eᶜ ≤ δ)
    (hTail : (∫ ω, ∫ x, SelectionAnnularHeat.tailTest r (x - center) ∂ρ ω ∂Q) ≤ ε) :
    1 - δ - ε ≤ ∫ ω in E, (∫ x, φ x ∂ρ ω) ∂Q := by
  let K (ω : Ω) := ∫ x, φ x ∂ρ ω
  let T (ω : Ω) := ∫ x, SelectionAnnularHeat.tailTest r (x - center) ∂ρ ω
  have hTm := (SelectionAnnularHeat.measurable_tailTest r).comp (measurable_id.sub_const center)
  have hT₀ (x : ℝ) : 0 ≤ SelectionAnnularHeat.tailTest r (x - center) :=
    indicator_nonneg (fun _ _ => zero_le_one) (x - center)
  have hT₁ (x : ℝ) : SelectionAnnularHeat.tailTest r (x - center) ≤ 1 :=
    indicator_le_self' (fun _ _ => zero_le_one) (x - center)
  have hKi : Integrable K Q := (integrable_bounded_subprobability_test hρ hρ₁ hφ hφ₀ hφ₁).2
  have hTi : Integrable T Q := (integrable_bounded_subprobability_test hρ hρ₁ hTm hT₀ hT₁).2
  have hSlice : ∀ᵐ ω ∂Q, 1 ≤ K ω + T ω := by
    filter_upwards [hρP] with ω hw
    letI := hw
    have hk : Integrable φ (ρ ω) := (integrable_const (1 : ℝ)).mono' hφ.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (hφ₀ x)).trans_le (hφ₁ x))
    have ht : Integrable (fun x => SelectionAnnularHeat.tailTest r (x - center)) (ρ ω) :=
      (integrable_const (1 : ℝ)).mono' hTm.aestronglyMeasurable
        (ae_of_all _ fun x => (Real.norm_of_nonneg (hT₀ x)).trans_le (hT₁ x))
    have he (x : ℝ) : 1 ≤ φ x + SelectionAnnularHeat.tailTest r (x - center) := by
      by_cases hx : |x - center| < r
      · rw [hPlateau x hx]
        exact le_add_of_nonneg_right (hT₀ _)
      · have hv : SelectionAnnularHeat.tailTest r (x - center) = 1 :=
          indicator_of_mem (show x - center ∈ {z : ℝ | r ≤ |z|} from le_of_not_gt hx) _
        rw [hv]
        exact le_add_of_nonneg_left (hφ₀ _)
    have hi := integral_mono (integrable_const (1 : ℝ)) (hk.add ht) he
    change (∫ _ : ℝ, (1 : ℝ) ∂ρ ω) ≤ ∫ x, φ x + SelectionAnnularHeat.tailTest r (x - center) ∂ρ ω at hi
    simpa only [integral_const, measureReal_univ_eq_one, one_smul, integral_add hk ht, K, T] using hi
  have hEi : Integrable (fun _ : Ω => (1 : ℝ)) (Q.restrict E) := integrable_const _
  have hSel := integral_mono_ae hEi (hKi.integrableOn.add hTi.integrableOn) (ae_restrict_of_ae hSlice)
  have hTE : (∫ ω in E, T ω ∂Q) ≤ ε :=
    (setIntegral_le_integral hTi (ae_of_all _ fun _ => integral_nonneg hT₀)).trans hTail
  have hMass := measureReal_add_measureReal_compl (μ := Q) hE
  rw [measureReal_univ_eq_one] at hMass
  have hSel' : Q.real E ≤ (∫ ω in E, K ω ∂Q) + ∫ ω in E, T ω ∂Q := by
    change (∫ ω in E, (1 : ℝ) ∂Q) ≤ ∫ ω in E, K ω + T ω ∂Q at hSel
    have he : (∫ ω in E, K ω + T ω ∂Q) = (∫ ω in E, K ω ∂Q) + (∫ ω in E, T ω ∂Q) :=
      integral_add hKi.integrableOn hTi.integrableOn
    simpa only [setIntegral_const, smul_eq_mul, mul_one, he] using hSel
  linarith

/-- A bound on the reciprocal freeze mass transfers a positive
normalized cutoff pairing back to the reference selected expectation. -/
theorem original_selected_gap_pairing_lower
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Z M d A : Ω → ℝ} (hZ : Measurable[m] Z) (hM : Measurable[m] M)
    (hA : @Measurable Ω ℝ mΩ _ A)
    (hA₀ : 0 ≤ᵐ[P] A) (hTrim : Q.trim hm = (@likelihoodMeasure Ω mΩ P A).trim hm)
    (hZd : Integrable (fun ω => d ω * Z ω) P)
    (hZi : Integrable Z P) (hZ₀ : 0 ≤ᵐ[P] Z)
    (hId : ∀ᵐ ω ∂P, A ω = d ω * M ω ∧ (Z ω ≠ 0 → 0 < M ω))
    {L : ℝ} (hL : 0 < L) (hd : ∀ᵐ ω ∂P, d ω ≤ L⁻¹) :
    L * (∫ ω, Z ω / M ω ∂Q) ≤ ∫ ω, Z ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨_, he⟩ := integral_likelihood_normalized_selected hm hZ hM hA hA₀ hTrim hZd hId
  rw [he, ← integral_const_mul]
  apply integral_mono_ae (hZd.const_mul L) hZi
  filter_upwards [hZ₀, hd] with ω hz hdω
  calc
    _ = (L * d ω) * Z ω := by ring
    _ ≤ (L * L⁻¹) * Z ω :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdω hL.le) hz
    _ = Z ω := by rw [mul_inv_cancel₀ hL.ne', one_mul]

/-- The response stays positive when the random freeze mass is
bounded below for the positive signal and above for the error. -/
theorem selected_response_positive_of_two_mass_bounds
    {m aLow aHigh q error loss Δ : ℝ}
    (hm : 0 < m) (haLow : 0 < aLow) (haHigh : 0 ≤ aHigh) (hErr : 0 ≤ error)
    (hBudget : loss + (aHigh / aLow) * error ≤ 1 / 2)
    (hCut : 1 - loss ≤ q) (hCompare : (aLow * m) * q - (aHigh * m) * error ≤ Δ) :
    aLow / 2 * m ≤ Δ := by
  have he : (aLow * m) * ((aHigh / aLow) * error) = (aHigh * m) * error := by
    field_simp [haLow.ne']
  have hq : 1 / 2 ≤ q - (aHigh / aLow) * error := by linarith
  calc
    _ = (aLow * m) * (1 / 2) := by ring
    _ ≤ (aLow * m) * (q - (aHigh / aLow) * error) :=
      mul_le_mul_of_nonneg_left hq (mul_nonneg haLow.le hm.le)
    _ = (aLow * m) * q - (aHigh * m) * error := by rw [mul_sub, he]
    _ ≤ Δ := hCompare

end SBM
