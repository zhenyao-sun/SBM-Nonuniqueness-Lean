import SBM.TemperedPathPolish
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory Set Topology

namespace SBM

/-- The countable Brownian-coordinate space in the joint limit argument. -/
abbrev BrownianCoordinatePathSpace := ℕ → C(Ici (0 : ℝ), ℝ)

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

instance instPolishSpaceBrownianCoordinatePathSpace : PolishSpace BrownianCoordinatePathSpace := inferInstance

/-- The path space for two tempered fields and all Brownian coordinates. -/
abbrev TemperedJointLawSpace := TemperedPathSpace × TemperedPathSpace × BrownianCoordinatePathSpace

theorem polishSpace_temperedJointLawSpace : PolishSpace TemperedJointLawSpace :=
  inferInstance

/-- Simultaneous tightness of the two projected families gives tightness of
the joint family, by taking products of the compact sets for the margins. -/
theorem isTightMeasureSet_of_tight_prod_marginals
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    {S : Set (Measure (X × Y))}
    (hX : IsTightMeasureSet ((Measure.map Prod.fst) '' S))
    (hY : IsTightMeasureSet ((Measure.map Prod.snd) '' S)) :
    IsTightMeasureSet S := by
  rw [IsTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hX hY ⊢
  intro ε hε
  obtain ⟨K, hK, hXK⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨L, hL, hYL⟩ := hY (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨K ×ˢ L, hK.prod hL, fun ν hν ↦ ?_⟩
  have hKL : (K ×ˢ L)ᶜ = Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ := by
    ext p
    change (¬ (p.1 ∈ K ∧ p.2 ∈ L)) ↔ (p.1 ∉ K ∨ p.2 ∉ L)
    exact not_and_or
  rw [hKL]
  calc
    _ ≤ ν (Prod.fst ⁻¹' Kᶜ) + ν (Prod.snd ⁻¹' Lᶜ) := measure_union_le _ _
    _ = (Measure.map Prod.fst ν) Kᶜ + (Measure.map Prod.snd ν) Lᶜ := by
      rw [Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl,
        Measure.map_apply measurable_snd hL.isClosed.measurableSet.compl]
    _ ≤ ε / 2 + ε / 2 := add_le_add
      (hXK _ (mem_image_of_mem _ hν)) (hYL _ (mem_image_of_mem _ hν))
    _ = ε := ENNReal.add_halves ε

/-- High probability of the archive's deterministic Hölder and growth events
suffices for marginal tightness in the weighted path topology. -/
theorem isTightMeasureSet_temperedPath_of_highProbability
    [MeasurableSpace TemperedPathSpace] {S : Set (Measure TemperedPathSpace)}
    (h : ∀ ε : ENNReal, 0 < ε → ∃ (A : Set TemperedSurface)
      (hA : TemperedSurfaceUniformGrowth A),
      (∀ n : ℕ, EquicontinuousOn (fun f : A ↦ (f.val : TemperedSurfaceDomain → ℝ))
        (temperedSurfaceBox n)) ∧
      ∀ ν ∈ S, ν (range hA.toPathSpace)ᶜ ≤ ε) :
    IsTightMeasureSet S := by
  rw [IsTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨A, hA, heq, hprob⟩ := h ε hε
  refine ⟨range hA.closure.toPathSpace, hA.isCompact_toPathSpace_closure heq, fun ν hν ↦ ?_⟩
  refine (measure_mono (compl_subset_compl.mpr ?_)).trans (hprob ν hν)
  rintro _ ⟨f, rfl⟩
  refine ⟨⟨f.val, subset_closure f.property⟩, TemperedPathSpace.eval_injective ?_⟩
  funext p
  simp only [TemperedSurfaceUniformGrowth.eval_toPathSpace]

/-- Three marginal tightness statements suffice for a family of joint laws. -/
theorem isTightMeasureSet_of_tight_three_marginals {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space X] [T2Space Y] [T2Space Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y] [OpensMeasurableSpace Z]
    [SecondCountableTopology Y] [SecondCountableTopology Z]
    {S : Set (Measure (X × Y × Z))}
    (hX : IsTightMeasureSet ((Measure.map Prod.fst) '' S))
    (hY : IsTightMeasureSet ((Measure.map fun p : X × Y × Z ↦ p.2.1) '' S))
    (hZ : IsTightMeasureSet ((Measure.map fun p : X × Y × Z ↦ p.2.2) '' S)) :
    IsTightMeasureSet S := by
  apply isTightMeasureSet_of_tight_prod_marginals hX
  apply isTightMeasureSet_of_tight_prod_marginals
  · rw [image_image]
    simpa only [Function.comp_def, Measure.map_map measurable_fst measurable_snd] using hY
  · rw [image_image]
    simpa only [Function.comp_def, Measure.map_map measurable_snd measurable_snd] using hZ

/-- For the archive's joint family, the Brownian-coordinate law is fixed.
The two field marginals' tightness therefore suffices. -/
theorem isTightMeasureSet_temperedJointLaw_of_fixedNoise
    [MeasurableSpace TemperedPathSpace] [BorelSpace TemperedPathSpace]
    [MeasurableSpace BrownianCoordinatePathSpace] [BorelSpace BrownianCoordinatePathSpace]
    {S : Set (Measure TemperedJointLawSpace)} (noise : Measure BrownianCoordinatePathSpace)
    [IsFiniteMeasure noise]
    (h₁ : IsTightMeasureSet ((Measure.map Prod.fst) '' S))
    (h₂ : IsTightMeasureSet ((Measure.map fun p : TemperedJointLawSpace ↦ p.2.1) '' S))
    (hnoise : ∀ ν ∈ S, Measure.map (fun p : TemperedJointLawSpace ↦ p.2.2) ν = noise) :
    IsTightMeasureSet S := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable BrownianCoordinatePathSpace
  refine isTightMeasureSet_of_tight_three_marginals h₁ h₂
    ((isTightMeasureSet_singleton (μ := noise)).subset ?_)
  rintro ν ⟨ρ, hρ, rfl⟩
  exact mem_singleton_iff.mpr (hnoise ρ hρ)

/-- A map into the tempered path space is Borel measurable exactly when its
evaluations on a countable dense set of space-time points are measurable. -/
theorem TemperedPathSpace.measurable_iff_eval_dense {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace TemperedPathSpace] [BorelSpace TemperedPathSpace]
    {F : Ω → TemperedPathSpace} {d : ℕ → TemperedSurfaceDomain} (hd : DenseRange d) :
    Measurable F ↔ ∀ n : ℕ, Measurable (fun ω ↦ (F ω).eval (d n)) := by
  constructor
  · exact fun h n ↦ (TemperedPathSpace.continuous_eval (d n)).measurable.comp h
  · intro h
    let E : TemperedPathSpace → ℕ → ℝ := fun u n ↦ u.eval (d n)
    have hE : Measurable E :=
      (continuous_pi fun n ↦ TemperedPathSpace.continuous_eval (d n)).measurable
    have hEinj : Function.Injective E := by
      intro u v huv
      apply TemperedPathSpace.eval_injective
      exact hd.equalizer u.toSurface.continuous v.toSurface.continuous huv
    exact (hE.measurableEmbedding hEinj).measurable_comp_iff.mp (measurable_pi_lambda _ h)

end SBM
