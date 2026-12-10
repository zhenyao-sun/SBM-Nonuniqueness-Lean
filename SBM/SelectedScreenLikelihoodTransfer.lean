import SBM.SelectedSourceConditionalChange
import SBM.LikelihoodMomentBounds
import SBM.RegularizedSelectedInitialScreen

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A bounded likelihood whose mean is one at selection preserves
the mass of the selected event and bounds nonnegative observations
under the tilted conditional law. -/
theorem selected_likelihood_moment_le
    (F : Filtration ℝ mΩ) {a : ℝ}
    {E : Set Ω} (hE : MeasurableSet[F a] E)
    {L X : Ω → ℝ} (hL : Measurable L) (hLi : Integrable L P)
    (hL₀ : ∀ ω, 0 ≤ L ω) (hStart : P[L | F a] =ᵐ[P] 1)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ᵐ ω ∂P, L ω ≤ C)
    (hX : Integrable X P[|E]) (hX₀ : 0 ≤ᵐ[P[|E]] X) :
    let Q := likelihoodMeasure P L
    Integrable X Q[|E] ∧ (∫ ω, X ω ∂Q[|E]) ≤ C * ∫ ω, X ω ∂P[|E] := by
  intro Q
  have hMean : (∫ ω, L ω ∂P) = 1 := by
    rw [← integral_condExp (F.le a), integral_congr_ae hStart]
    simp only [Pi.one_apply, integral_const, measureReal_univ_eq_one, one_smul]
  have hTrim := likelihoodMeasure_trim_eq_of_condExp_one F a hL hLi hL₀ hMean hStart.symm
  have hEeq : Q E = P E := by
    have he := congrArg (fun μ : @Measure Ω (F a) => μ E) hTrim
    simpa only [trim_measurableSet_eq _ hE] using he
  have hDom : Q[|E] ≤ ENNReal.ofReal C • P[|E] := by
    change (Q E)⁻¹ • Q.restrict E ≤ ENNReal.ofReal C • ((P E)⁻¹ • P.restrict E)
    rw [hEeq]
    calc
      _ ≤ (P E)⁻¹ • (ENNReal.ofReal C • P).restrict E := by
        intro A
        simp only [Measure.smul_apply, smul_eq_mul]
        exact mul_le_mul_left' (Measure.restrict_mono le_rfl (likelihoodMeasure_le_smul hBound) A) _
      _ = _ := by rw [Measure.restrict_smul, smul_comm]
  have hXi := hX.smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top
  refine ⟨hXi.mono_measure hDom, (integral_mono_measure hDom ?_ hXi).trans_eq ?_⟩
  · exact hX₀.filter_mono (Measure.ae_smul_measure_le _)
  · rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul]

/-- An integrable nonnegative screen bound transfers to a replay
observation with the same selected tilted law. -/
theorem selected_replay_moment_le_of_likelihood
    {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ}
    (F : Filtration ℝ mΩ) {a : ℝ} {E : Set Ω} (hE : MeasurableSet[F a] E)
    {L X : Ω → ℝ} {Y : Ξ → ℝ}
    (hL : Measurable L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hStart : P[L | F a] =ᵐ[P] 1)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ᵐ ω ∂P, L ω ≤ C)
    (hX : Integrable X P[|E]) (hX₀ : 0 ≤ᵐ[P[|E]] X)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hLaw : μ.map Y = ((likelihoodMeasure P L)[|E]).map X) :
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ C * ∫ ω, X ω ∂P[|E] := by
  obtain ⟨hI, hU⟩ := selected_likelihood_moment_le F hE hL hLi hL₀ hStart hC hBound hX hX₀
  have hXmap : Integrable (fun x : ℝ => x) (((likelihoodMeasure P L)[|E]).map X) :=
    (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable hXm.aemeasurable).2 hI
  rw [← hLaw] at hXmap
  refine ⟨(integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable hYm.aemeasurable).1 hXmap, ?_⟩
  calc
    (∫ ω, Y ω ∂μ) = ∫ x : ℝ, x ∂μ.map Y :=
      (integral_map hYm.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm
    _ = ∫ ω, X ω ∂(likelihoodMeasure P L)[|E] := by
      rw [hLaw]
      exact integral_map hXm.aemeasurable stronglyMeasurable_id.aestronglyMeasurable
    _ ≤ _ := hU

end SBM
