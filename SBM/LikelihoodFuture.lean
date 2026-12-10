import SBM.LikelihoodBasis
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal

namespace SBM

/-- An observation independent of the current past keeps its law and
its independence after a likelihood change measurable in that past. -/
theorem law_indep_likelihood_of_past {Ω E : Type} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {L : Ω → ℝ} (hL : Measurable[m] L)
    (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω) (hmean : ∫ ω, L ω ∂P = 1)
    {X : Ω → E} (hX : Measurable X) (hI : Indep (MeasurableSpace.comap X inferInstance) m P) :
    HasLaw X (P.map X) (likelihoodMeasure P L) ∧
      Indep (MeasurableSpace.comap X inferInstance) m (likelihoodMeasure P L) := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  have hQreal {A : Set Ω} (hA : MeasurableSet A) : Q.real A = ∫ ω in A, L ω ∂P := by
    change (P.withDensity (fun ω => ENNReal.ofReal (L ω))).real A = _
    rw [measureReal_def, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hLi.integrableOn (ae_of_all _ hL₀),
      ENNReal.toReal_ofReal (setIntegral_nonneg hA (fun ω _ => hL₀ ω))]
  have hfactor (A : Set Ω) (hA : MeasurableSet[m] A) (B : Set E) (hB : MeasurableSet B) :
      Q (X ⁻¹' B ∩ A) = P (X ⁻¹' B) * Q A := by
    let U := A.indicator L
    let V := (X ⁻¹' B).indicator (fun _ => (1 : ℝ))
    have hA' := hm A hA
    have hB' := hX hB
    have hUm : Measurable[m] U := hL.indicator hA
    have hVm : Measurable[MeasurableSpace.comap X inferInstance] V :=
      measurable_const.indicator (measurableSet_comap.mpr ⟨B, hB, rfl⟩)
    have hI' : IndepFun U V P := indep_of_indep_of_le_right
      (indep_of_indep_of_le_left hI.symm hUm.comap_le) hVm.comap_le
    have hV' : Measurable V := hVm.mono hX.comap_le le_rfl
    have hv (ω : Ω) : U ω * V ω = (X ⁻¹' B ∩ A).indicator L ω := by
      by_cases h₁ : ω ∈ A <;> by_cases h₂ : X ω ∈ B <;> simp [U, V, h₁, h₂]
    have hreal : Q.real (X ⁻¹' B ∩ A) = P.real (X ⁻¹' B) * Q.real A := by
      rw [hQreal (hB'.inter hA'), hQreal hA', ← integral_indicator (hB'.inter hA'),
        ← integral_indicator hA']
      simp only [← hv]
      rw [hI'.integral_fun_mul_eq_mul_integral (hUm.mono hm le_rfl).aestronglyMeasurable
        hV'.aestronglyMeasurable]
      change (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P) = P.real (X ⁻¹' B) * ∫ ω, U ω ∂P
      rw [show (∫ ω, V ω ∂P) = P.real (X ⁻¹' B) from integral_indicator_one hB', mul_comm]
    apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) |>.mp
    rw [ENNReal.toReal_mul]
    exact hreal
  have hmap : Q.map X = P.map X := by
    ext B hB
    rw [Measure.map_apply hX hB, Measure.map_apply hX hB]
    simpa only [inter_univ, measure_univ, mul_one] using
      hfactor univ (MeasurableSet.univ (m := m)) B hB
  refine ⟨⟨hX.aemeasurable, hmap⟩, ?_⟩
  rw [Indep_iff]
  intro B A hB hA
  obtain ⟨D, hD, rfl⟩ := measurableSet_comap.mp hB
  have h := congrArg (fun μ : Measure E => μ D) hmap
  change (Q.map X) D = (P.map X) D at h
  rw [Measure.map_apply hX hD, Measure.map_apply hX hD] at h
  rw [h, hfactor A hA D hD]

end SBM
