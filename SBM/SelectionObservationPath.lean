import SBM.SelectionUniformSeparationTest
import SBM.SelectionLimitPath

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace SBM.SelectionObservationPath

open SBM.SelectionLimit SBM.SelectionUniformSeparationTest

/-- The fixed rectangle in the archived nonuniqueness argument. -/
def observationRectangle : Set (ℝ × ℝ) := Icc 1 3 ×ˢ Icc (-3) 3

theorem measurable_observationRectangle : MeasurableSet observationRectangle :=
  measurableSet_Icc.prod measurableSet_Icc

instance observationRectangle_compact : CompactSpace observationRectangle :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

noncomputable def observationMeasure : Measure observationRectangle :=
  volume.comap Subtype.val

instance observationMeasure_finite : IsFiniteMeasure observationMeasure := by
  constructor
  have he := MeasurableEmbedding.subtype_coe measurable_observationRectangle
  rw [observationMeasure, he.comap_apply, image_univ, Subtype.range_coe]
  exact (isCompact_Icc.prod isCompact_Icc : IsCompact observationRectangle).measure_lt_top

abbrev WeightedPath := C(Ici (0 : ℝ), WeightedProfile)

def observationTime (p : observationRectangle) : Ici (0 : ℝ) :=
  ⟨p.val.1, zero_le_one.trans p.property.1.1⟩

theorem continuous_observationTime : Continuous observationTime :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

private theorem continuous_observationSpace :
    Continuous (fun p : observationRectangle => p.val.2) :=
  continuous_snd.comp (continuous_subtype_val :
    Continuous (Subtype.val : observationRectangle → ℝ × ℝ))

/-- Restriction of the unweighted field values on the weight-one
path space. The domain of the restriction is fixed across the sequence. -/
noncomputable def observePath : C(WeightedPath, C(observationRectangle, ℝ)) := by
  letI : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  let k : WeightedPath × observationRectangle → WeightedProfile × ℝ := fun p =>
    (p.1 (observationTime p.2), p.2.val.2)
  have he : Continuous (fun p : WeightedPath × Ici (0 : ℝ) => p.1 p.2) := continuous_eval
  have ht : Continuous (fun p : WeightedPath × observationRectangle =>
      (p.1, observationTime p.2)) :=
    continuous_fst.prodMk (continuous_observationTime.comp continuous_snd)
  have hk : Continuous k :=
    (he.comp ht).prodMk (continuous_observationSpace.comp continuous_snd)
  let f : C(WeightedProfile × ℝ, ℝ) := ⟨_, continuous_fieldValue⟩
  let g : C(WeightedPath × observationRectangle, WeightedProfile × ℝ) := ⟨k, hk⟩
  exact (f.comp g).curry

theorem continuous_observePath : Continuous observePath := observePath.continuous

/-- This is the same squared rectangle distance as the archived
unforced-versus-perturbed comparison uses. -/
theorem observationDistance_observePath_eq (u v : WeightedPath) :
    observationDistance observationMeasure (observePath u, observePath v) =
      ∫ p in observationRectangle, (if h : 0 ≤ p.1 then
        fieldValue (u ⟨p.1, h⟩) p.2 - fieldValue (v ⟨p.1, h⟩) p.2 else 0) ^ 2 := by
  rw [observationDistance_eq]
  let f : ℝ × ℝ → ℝ := fun p => (if h : 0 ≤ p.1 then
    fieldValue (u ⟨p.1, h⟩) p.2 - fieldValue (v ⟨p.1, h⟩) p.2 else 0) ^ 2
  have he : (fun x : observationRectangle => (observePath u x - observePath v x) ^ 2) =
      fun x : observationRectangle => f x := by
    ext x
    have hx : 0 ≤ x.val.1 := (observationTime x).property
    simp only [f, dif_pos hx]
    rfl
  rw [he]
  exact integral_subtype_comap measurable_observationRectangle f

/-- Joint restriction used to transport the observation test. -/
noncomputable def observePair : C(WeightedPath × WeightedPath,
    C(observationRectangle, ℝ) × C(observationRectangle, ℝ)) :=
  ⟨fun p => (observePath p.1, observePath p.2),
    (continuous_observePath.comp continuous_fst).prodMk
      (continuous_observePath.comp continuous_snd)⟩

/-- The finite protocol's Hilbert distance is the expected observation
distance under the regularized pair law. -/
theorem expected_observationDistance_of_path_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace (WeightedPath × WeightedPath)]
    [OpensMeasurableSpace (WeightedPath × WeightedPath)]
    {Q : Measure (WeightedPath × WeightedPath)} {X Y : Ω → WeightedPath}
    (hlaw : HasLaw (fun w => (X w, Y w)) Q P) :
    (∫ w, ‖ContinuousMap.toLp 2 observationMeasure ℝ (observePath (X w)) -
      ContinuousMap.toLp 2 observationMeasure ℝ (observePath (Y w))‖ ^ 2 ∂P) =
      ∫ p, observationDistance observationMeasure (observePair p) ∂Q := by
  have hL := (ContinuousMap.toLp (E := ℝ) 2 observationMeasure ℝ).continuous
  have h : Continuous (fun p => observationDistance observationMeasure (observePair p)) :=
    ((hL.comp (continuous_fst.comp observePair.continuous)).sub
      (hL.comp (continuous_snd.comp observePair.continuous))).norm.pow 2
  exact hlaw.integral_comp h.aestronglyMeasurable

/-- Pull back the bounded observation test to the full weighted path
pair space. Thus the same test is usable directly on the joint laws. -/
noncomputable def pathSeparationTest (K : ℝ) (hK : 0 ≤ K) : WeightedPath × WeightedPath →ᵇ ℝ :=
  (boundedObservationTest observationMeasure K hK).compContinuous observePair

@[simp] theorem pathSeparationTest_apply (K : ℝ) (hK : 0 ≤ K)
    (p : WeightedPath × WeightedPath) :
    pathSeparationTest K hK p =
      min (observationDistance observationMeasure (observePath p.1, observePath p.2)) K := rfl

/-- The fixed path test from the finite separation constant and the
regularized marginal fourth moments. The weak-limit assertion is
conditional only on convergence of the joint path laws. -/
theorem uniform_path_separation_test [MeasurableSpace (WeightedPath × WeightedPath)]
    [OpensMeasurableSpace (WeightedPath × WeightedPath)]
    {P : ℕ → ProbabilityMeasure (WeightedPath × WeightedPath)} {d L : ℝ}
    (hd : 0 < d) (hL : 0 ≤ L)
    (hsep : ∀ n, d ≤ ∫ p, observationDistance observationMeasure (observePair p)
      ∂(P n : Measure (WeightedPath × WeightedPath)))
    (h₁ : ∀ n x, Integrable (fun p : WeightedPath × WeightedPath => observePath p.1 x ^ 4)
      (P n : Measure (WeightedPath × WeightedPath)) ∧
      (∫ p, observePath p.1 x ^ 4 ∂(P n : Measure (WeightedPath × WeightedPath))) ≤ L)
    (h₂ : ∀ n x, Integrable (fun p : WeightedPath × WeightedPath => observePath p.2 x ^ 4)
      (P n : Measure (WeightedPath × WeightedPath)) ∧
      (∫ p, observePath p.2 x ^ 4 ∂(P n : Measure (WeightedPath × WeightedPath))) ≤ L) :
    ∃ K : ℝ, ∃ hK : 0 < K,
      (∀ n, d / 2 ≤ ∫ p, pathSeparationTest K hK.le p ∂(P n : Measure (WeightedPath × WeightedPath))) ∧
      (∀ Q : ProbabilityMeasure (WeightedPath × WeightedPath), Tendsto P atTop (𝓝 Q) →
        d / 2 ≤ ∫ p, pathSeparationTest K hK.le p ∂(Q : Measure _)) := by
  have he : Continuous (fun p : C(observationRectangle, ℝ) × observationRectangle =>
      p.1 p.2) := continuous_eval
  have hu : Continuous (fun p : (WeightedPath × WeightedPath) × observationRectangle =>
      observePath p.1.1 p.2) :=
    he.comp (((continuous_observePath.comp continuous_fst).comp continuous_fst).prodMk continuous_snd)
  have hv : Continuous (fun p : (WeightedPath × WeightedPath) × observationRectangle =>
      observePath p.1.2 p.2) :=
    he.comp (((continuous_observePath.comp continuous_snd).comp continuous_fst).prodMk continuous_snd)
  have hi (n : ℕ) := moment_of_marginal_fourth observationMeasure
    (P := (P n : Measure (WeightedPath × WeightedPath)))
    (U := fun p => observePath p.1) (V := fun p => observePath p.2)
    ((hu.sub hv).pow 4).measurable (h₁ n) (h₂ n)
  obtain ⟨K, hK, T, hT, hfinite, hlim⟩ :=
    uniform_bounded_observation_test observationMeasure observePair hd
      (show 0 ≤ 16 * (observationMeasure.real univ) ^ 2 * L by positivity)
      (fun n => (hi n).1) (fun n => (hi n).2.1) hsep (fun n => (hi n).2.2)
  have heq : (fun p => pathSeparationTest K hK.le p) = fun p => T p := by
    funext p
    exact (hT p).symm
  exact ⟨K, hK, by simpa only [heq] using hfinite, by simpa only [heq] using hlim⟩

end SBM.SelectionObservationPath
