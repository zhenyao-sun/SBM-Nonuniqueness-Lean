import SBM.TemperedMarginalHeatTranslation
import Mathlib.MeasureTheory.Constructions.Projective

open Set TopologicalSpace MeasureTheory

namespace SBM

/-- The fixed dense sequence of nonnegative times and spatial locations. -/
noncomputable def temperedObservationPoint (n : ℕ) : TemperedSurfaceDomain := by
  letI : Nonempty TemperedSurfaceDomain := ⟨(⟨0, by simp⟩, 0)⟩
  exact denseSeq TemperedSurfaceDomain n

theorem denseRange_temperedObservationPoint : DenseRange temperedObservationPoint := by
  letI : Nonempty TemperedSurfaceDomain := ⟨(⟨0, by simp⟩, 0)⟩
  exact denseRange_denseSeq TemperedSurfaceDomain

/-- Evaluate a tempered path along the fixed dense sequence. -/
noncomputable def temperedCountableObservations (u : TemperedPathSpace) (n : ℕ) : ℝ :=
  u.eval (temperedObservationPoint n)

theorem continuous_temperedCountableObservations : Continuous temperedCountableObservations :=
  continuous_pi fun n ↦ TemperedPathSpace.continuous_eval (temperedObservationPoint n)

theorem injective_temperedCountableObservations : Function.Injective temperedCountableObservations := by
  intro u v h
  apply TemperedPathSpace.eval_injective
  exact denseRange_temperedObservationPoint.equalizer u.toSurface.continuous v.toSurface.continuous h

/-- Finite evaluations of a translated path add the heat evolution at the
specified observation points, including time zero. -/
@[simp] theorem temperedCountableObservations_boundedHeatTranslate
    (u : TemperedPathSpace) (f : ℝ → ℝ) (hf : Continuous f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) (n : ℕ) :
    temperedCountableObservations ((boundedHeatPath f hf hM).translate u) n =
      heatFlow f (temperedObservationPoint n).1 (temperedObservationPoint n).2 +
        temperedCountableObservations u n := by
  simp only [temperedCountableObservations, TemperedPathSpace.eval_translate, eval_boundedHeatPath]

/-- The countable observations give the path Borel σ-algebra. -/
theorem measurableEmbedding_temperedCountableObservations
    [MeasurableSpace TemperedPathSpace] [BorelSpace TemperedPathSpace] :
    MeasurableEmbedding temperedCountableObservations :=
  continuous_temperedCountableObservations.measurableEmbedding injective_temperedCountableObservations

/-- Finite joint distributions on the countable observation set determine the
finite measure on the full tempered path space. -/
theorem temperedMeasure_eq_of_finite_countableObservations
    [MeasurableSpace TemperedPathSpace] [BorelSpace TemperedPathSpace]
    {μ ν : Measure TemperedPathSpace} [IsFiniteMeasure μ]
    (h : ∀ J : Finset ℕ, μ.map (fun u ↦ J.restrict (temperedCountableObservations u)) =
      ν.map (fun u ↦ J.restrict (temperedCountableObservations u))) :
    μ = ν := by
  let f := temperedCountableObservations
  have hf : MeasurableEmbedding f := measurableEmbedding_temperedCountableObservations
  let Q (J : Finset ℕ) := μ.map (fun u ↦ J.restrict (f u))
  letI (J : Finset ℕ) : IsFiniteMeasure (Q J) := Measure.isFiniteMeasure_map _ _
  have hmap (m : Measure TemperedPathSpace) (J : Finset ℕ) :
      (m.map f).map J.restrict = m.map (fun u ↦ J.restrict (f u)) :=
    Measure.map_map (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _) hf.measurable
  have hμ : IsProjectiveLimit (μ.map f) Q := fun J ↦ hmap μ J
  have hν : IsProjectiveLimit (ν.map f) Q := fun J ↦ (hmap ν J).trans (h J).symm
  have hpush := hμ.unique hν
  ext A hA
  have himage := congrArg (fun m : Measure (ℕ → ℝ) ↦ m (f '' A)) hpush
  change (μ.map f) (f '' A) = (ν.map f) (f '' A) at himage
  rwa [hf.map_apply, hf.map_apply, hf.injective.preimage_image] at himage

/-- It suffices to identify the finite-dimensional distributions of the
actual marginal laws with the translated convolution marginals. -/
theorem isTightMeasureSet_of_finite_countableObservations_boundedHeatTranslate {ι : Type*}
    [MeasurableSpace TemperedPathSpace] [BorelSpace TemperedPathSpace]
    {P Q : ι → Measure TemperedPathSpace} [∀ i, IsFiniteMeasure (Q i)] {p γ : ℝ}
    (hp : 8 < p) (hγ : 0 < γ) (hγp : γ < 1 / 4 - 2 / p)
    (hm : ArchivedMarginalRectangleMoments P p)
    (f : ℝ → ℝ) (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (h : ∀ i (J : Finset ℕ),
      (Q i).map (fun u ↦ J.restrict (temperedCountableObservations u)) =
        ((P i).map (boundedHeatPath f hf hM).translate).map
          (fun u ↦ J.restrict (temperedCountableObservations u))) :
    IsTightMeasureSet (range Q) := by
  have heq (i : ι) : Q i = (P i).map (boundedHeatPath f hf hM).translate :=
    temperedMeasure_eq_of_finite_countableObservations (h i)
  rw [funext heq]
  exact isTightMeasureSet_boundedHeatTranslate_of_archivedMarginalRectangleMoments
    hp hγ hγp hm f hf hM

end SBM
