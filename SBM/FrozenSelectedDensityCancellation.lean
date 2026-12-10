import SBM.SourceLikelihoodMixture
import SBM.FrozenInitialConditioning

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The selected terminal likelihood restricted to the present sigma
algebra is the original selected law weighted by the current density. -/
theorem selected_likelihood_trim_agrees_current
    (F : Filtration ℝ mΩ) {A : ℝ → Ω → ℝ} (hA : Martingale A F P)
    {a r T : ℝ} (har : a ≤ r) (hrT : r ≤ T)
    (hA₀ : ∀ s ω, 0 ≤ A s ω)
    (hAT : (∫ ω, A T ω ∂P) = 1) (hAa : A a =ᵐ[P] 1)
    {E : Set Ω} (hE : MeasurableSet[F a] E) :
    let Q := likelihoodMeasure P (A T)
    let P₀ := P[|E]
    let Q₀ := Q[|E]
    Q₀.trim (F.le r) = (likelihoodMeasure P₀ (A r)).trim (F.le r) := by
  intro Q P₀ Q₀
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability
    (hA.integrable T) (ae_of_all _ (hA₀ T)) hAT
  have hT : Measurable (A T) := (hA.1 T).measurable.mono (F.le T) le_rfl
  have hr : Measurable (A r) := (hA.1 r).measurable.mono (F.le r) le_rfl
  have hStart := likelihoodMeasure_trim_eq_of_condExp_one F a hT (hA.integrable T) (hA₀ T) hAT
    (hAa.symm.trans (hA.condExp_ae_eq (har.trans hrT)).symm)
  have hEeq : Q E = P E := by
    have heq := congrArg (fun μ : @Measure Ω (F a) => μ E) hStart
    simpa only [trim_measurableSet_eq _ hE] using heq
  have hEr := F.mono har _ hE
  have hEm := F.le a _ hE
  have hNow : (∫ ω, A r ω ∂P) = 1 := by
    rw [← integral_congr_ae (hA.condExp_ae_eq hrT), integral_condExp, hAT]
  let Qr := likelihoodMeasure P (A r)
  letI : IsProbabilityMeasure Qr := likelihoodMeasure_isProbability
    (hA.integrable r) (ae_of_all _ (hA₀ r)) hNow
  have hTrim : Q.trim (F.le r) = Qr.trim (F.le r) := by
    refine @Measure.ext Ω (F r) _ _ ?_
    intro B hB
    rw [trim_measurableSet_eq _ hB, trim_measurableSet_eq _ hB]
    have he := setIntegral_likelihoodMeasure F r hT (hA.integrable T) (hA₀ T)
      (Z := (1 : Ω → ℝ)) stronglyMeasurable_const
      (by simpa only [mul_one] using hA.integrable T)
      (hA.condExp_ae_eq hrT).symm hB
    have he' := setIntegral_likelihoodMeasure F r hr (hA.integrable r) (hA₀ r)
      (Z := (1 : Ω → ℝ)) stronglyMeasurable_const
      (by simpa only [mul_one] using hA.integrable r)
      (condExp_of_stronglyMeasurable (F.le r) (hA.1 r) (hA.integrable r)).symm.eventuallyEq hB
    have hh := he.trans he'.symm
    change (∫ ω in B, (1 : ℝ) ∂Q) = ∫ ω in B, (1 : ℝ) ∂Qr at hh
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply_univ] at hh
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q B) (measure_ne_top Qr B)).1 hh
  have hCond : likelihoodMeasure P₀ (A r) = (P E)⁻¹ • Qr.restrict E := by
    change ((P E)⁻¹ • P.restrict E).withDensity _ = _
    rw [withDensity_smul_measure, ← restrict_withDensity hEm]
    rfl
  refine @Measure.ext Ω (F r) _ _ ?_
  intro B hB
  rw [trim_measurableSet_eq _ hB, trim_measurableSet_eq _ hB, hCond]
  change ((Q E)⁻¹ • Q.restrict E) B = _
  rw [Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply (F.le r _ hB),
    Measure.restrict_apply (F.le r _ hB), hEeq]
  have heq := congrArg (fun μ : @Measure Ω (F r) => μ (B ∩ E)) hTrim
  change (Q.trim (F.le r)) (B ∩ E) = (Qr.trim (F.le r)) (B ∩ E) at heq
  rw [trim_measurableSet_eq _ (hB.inter hEr), trim_measurableSet_eq _ (hB.inter hEr)] at heq
  rw [heq]

omit [IsProbabilityMeasure P] in
/-- A normalized selected test cancels the current mass and retains
the random reciprocal freeze mass in the original expectation. -/
theorem integral_likelihood_normalized_selected
    {Q : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Z M d : Ω → ℝ} (hZ : Measurable[m] Z) (hM : Measurable[m] M)
    {A : Ω → ℝ} (hA : @Measurable Ω ℝ mΩ _ A) (hA₀ : 0 ≤ᵐ[P] A)
    (hTrim : Q.trim hm = (@likelihoodMeasure Ω mΩ P A).trim hm)
    (hZd : Integrable (fun ω => d ω * Z ω) P)
    (hId : ∀ᵐ ω ∂P, A ω = d ω * M ω ∧ (Z ω ≠ 0 → 0 < M ω)) :
    Integrable (fun ω => Z ω / M ω) Q ∧
      (∫ ω, Z ω / M ω ∂Q) = ∫ ω, d ω * Z ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  let Qr := likelihoodMeasure P A
  let g (ω : Ω) := Z ω / M ω
  have hg : Measurable[m] g := hZ.div hM
  have hEq : (fun ω => (ENNReal.ofReal (A ω)).toReal • g ω) =ᵐ[P] fun ω => d ω * Z ω := by
    filter_upwards [hA₀, hId] with ω hAω hw
    rw [smul_eq_mul, ENNReal.toReal_ofReal hAω]
    by_cases hz : Z ω = 0
    · simp [g, hz]
    · have hp := hw.2 hz
      simp only [g, hw.1]
      field_simp [hp.ne']
  have hQr : Integrable g Qr := by
    change Integrable g (P.withDensity (fun ω => ENNReal.ofReal (A ω)))
    exact (integrable_withDensity_iff_integrable_smul₀' (μ := P) (g := g) hA.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2 (hZd.congr hEq.symm)
  have hQg : Integrable g Q := by
    apply integrable_of_integrable_trim hm
    rw [hTrim]
    exact hQr.trim hm hg.stronglyMeasurable
  have hMean : (∫ ω, g ω ∂Q) = ∫ ω, d ω * Z ω ∂P := by
    calc
      _ = ∫ ω, g ω ∂Q.trim hm := integral_trim hm hg.stronglyMeasurable
      _ = ∫ ω, g ω ∂Qr.trim hm := by rw [hTrim]
      _ = ∫ ω, g ω ∂Qr := (integral_trim hm hg.stronglyMeasurable).symm
      _ = ∫ ω, d ω * Z ω ∂P := by
        change (∫ ω, g ω ∂P.withDensity (fun ω => ENNReal.ofReal (A ω))) = _
        rw [integral_withDensity_eq_integral_toReal_smul₀ hA.ennreal_ofReal.aemeasurable
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        exact integral_congr_ae hEq
  exact ⟨hQg, hMean⟩

omit [IsProbabilityMeasure P] in
/-- Cancellation with the random freeze mass. The bound only uses
the uniform upper bound of that initial mass on the selected event. -/
theorem integral_selected_stopped_over_mass
    {Q : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Z M d : Ω → ℝ} (hZ : Measurable[m] Z) (hM : Measurable[m] M)
    {A : Ω → ℝ} (hA : @Measurable Ω ℝ mΩ _ A) (hA₀ : 0 ≤ᵐ[P] A)
    (hTrim : Q.trim hm = (@likelihoodMeasure Ω mΩ P A).trim hm)
    (hZd : Integrable (fun ω => d ω * Z ω) P) (hZi : Integrable Z P)
    {C : ℝ} (_hC : 0 ≤ C)
    (hId : ∀ᵐ ω ∂P, A ω = d ω * M ω ∧ (Z ω ≠ 0 → 0 < M ω ∧ 1 ≤ C * d ω))
    (hZ₀ : 0 ≤ᵐ[P] Z) :
    Integrable (fun ω => Z ω / M ω) Q ∧
    (∫ ω, Z ω ∂P) ≤ C * ∫ ω, Z ω / M ω ∂Q := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hQg, hMean⟩ := integral_likelihood_normalized_selected hm hZ hM hA hA₀ hTrim hZd
    (hId.mono fun _ hw => ⟨hw.1, fun h => (hw.2 h).1⟩)
  refine ⟨hQg, ?_⟩
  rw [hMean, ← integral_const_mul]
  apply integral_mono_ae hZi (hZd.const_mul C)
  filter_upwards [hId, hZ₀] with ω hw hn
  by_cases he : Z ω = 0
  · simp [he]
  · rw [← mul_assoc]
    exact le_mul_of_one_le_left hn (hw.2 he).2

end SBM
