import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set

namespace SBM

/-- A conditional expectation identity descends to an image measure when
the image's conditioning information pulls back to the original past. -/
theorem condExp_map_of_tested_preimage {Ω S : Type*}
    [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S] {P : Measure Ω} [IsFiniteMeasure P]
    {F : MeasurableSpace Ω} {H : MeasurableSpace S} (hF : F ≤ mΩ) (hH : H ≤ mS)
    {Z : Ω → S} (hZ : @Measurable Ω S mΩ mS Z) (hP : H.comap Z ≤ F)
    {f g : S → ℝ} (hf : Integrable f (@Measure.map Ω S mΩ mS Z P)) (hg : Integrable g (@Measure.map Ω S mΩ mS Z P))
    (hgm : Measurable[H] g)
    (h : P[(f ∘ Z) | F] =ᵐ[P] (g ∘ Z)) :
    (@Measure.map Ω S mΩ mS Z P)[f | H] =ᵐ[@Measure.map Ω S mΩ mS Z P] g := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace S := mS
  have hfi : Integrable (f ∘ Z) P :=
    (integrable_map_measure hf.aestronglyMeasurable hZ.aemeasurable).mp hf
  let Q := Measure.map Z P
  have hgs : AEStronglyMeasurable[H] g Q :=
    @StronglyMeasurable.aestronglyMeasurable S ℝ _ H mS Q g hgm.stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq (m := H) (m₀ := mS) hH hf
    (fun _ _ _ => hg.integrableOn) (fun A hA _ => ?_) hgs).symm
  have hZA : MeasurableSet[F] (Z ⁻¹' A) := hP _ ⟨A, hA, rfl⟩
  have hAm : MeasurableSet[mS] A := hH _ hA
  have hZAm : MeasurableSet[mΩ] (Z ⁻¹' A) := hF _ hZA
  exact (setIntegral_map hAm hg.aestronglyMeasurable hZ.aemeasurable).trans
    ((setIntegral_congr_ae hZAm (h.symm.mono fun _ he _ => he)).trans
      ((setIntegral_condExp hF hfi hZA).trans
        (setIntegral_map hAm hf.aestronglyMeasurable hZ.aemeasurable).symm))

end SBM
