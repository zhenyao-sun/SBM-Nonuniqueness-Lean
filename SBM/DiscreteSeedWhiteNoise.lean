import SBM.WhiteNoise
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal

namespace SBM

variable {Ω Seed : Type} [mΩ : MeasurableSpace Ω] [mSeed : MeasurableSpace Seed]
variable [Countable Seed] [MeasurableSingletonClass Seed]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Seed} [IsProbabilityMeasure ν]

omit mΩ in
/-- For countably many measurable seed atoms, product measurability
can be checked on each seed section. -/
theorem measurableSet_discreteSeed_prod_iff (m : MeasurableSpace Ω) {A : Set (Ω × Seed)} :
    MeasurableSet[m.prod mSeed] A ↔
      ∀ e : Seed, MeasurableSet[m] ((fun ω => (ω, e)) ⁻¹' A) := by
  letI : MeasurableSpace Ω := m
  constructor
  · intro h e
    exact measurable_prodMk_right h
  · intro h
    have hA : A = ⋃ e : Seed, ((fun ω => (ω, e)) ⁻¹' A) ×ˢ {e} := by
      ext ⟨ω, e⟩
      simp only [mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff]
      exact ⟨fun hω => ⟨e, hω, rfl⟩, fun ⟨ε, hω, he⟩ => he ▸ hω⟩
    rw [hA]
    exact MeasurableSet.iUnion fun e => (h e).prod (measurableSet_singleton e)

/-- Adjoining countably supported independent seeds with positive
atom weights retains completeness and right continuity. -/
def StochasticBasis.withDiscreteSeeds (F : StochasticBasis Ω P) (hν : ∀ e, ν {e} ≠ 0) :
    StochasticBasis (Ω × Seed) (P.prod ν) where
  filtration :=
    { seq := fun t => (F.filtration t).prod mSeed
      mono' := by
        intro t u htu A hA
        apply (measurableSet_discreteSeed_prod_iff (F.filtration u)).2
        exact fun e => F.filtration.mono htu _ ((measurableSet_discreteSeed_prod_iff _).1 hA e)
      le' := by
        intro t A hA
        apply (measurableSet_discreteSeed_prod_iff mΩ).2
        exact fun e => F.filtration.le t _ ((measurableSet_discreteSeed_prod_iff _).1 hA e) }
  complete₀ := by
    intro A hA
    apply (measurableSet_discreteSeed_prod_iff (F.filtration 0)).2
    intro e
    apply F.complete₀
    let B := (fun ω => (ω, e)) ⁻¹' A
    have he : B ×ˢ {e} ⊆ A := by
      rintro ⟨ω, j⟩ ⟨hω, hj⟩
      have hj' : j = e := mem_singleton_iff.mp hj
      subst j
      exact hω
    have hz := measure_mono_null he hA
    rw [Measure.prod_prod, mul_eq_zero] at hz
    exact hz.resolve_right (hν e)
  rightContinuous := by
    intro t ht A hA
    apply (measurableSet_discreteSeed_prod_iff (F.filtration t)).2
    intro e
    exact F.rightContinuous t ht _ (fun u htu =>
      (measurableSet_discreteSeed_prod_iff (F.filtration u)).1 (hA u htu) e)

set_option maxHeartbeats 450000 in
/-- Pulling white noise back along the original sample coordinate
leaves it white after adjoining independent discrete seeds. -/
noncomputable def WhiteNoise.withDiscreteSeeds {F : StochasticBasis Ω P} (W : WhiteNoise F)
    (hν : ∀ e, ν {e} ≠ 0) : WhiteNoise (F.withDiscreteSeeds hν) where
  value r p := W.value r p.1
  adapted := by
    intro r
    have h := W.adapted r
    letI : MeasurableSpace Ω := F.filtration r.stop
    exact h.comp measurable_fst
  gaussian := by
    intro n R a
    let X (ω : Ω) := ∑ i, a i * W.value (R i) ω
    have hX : Measurable X :=
      Finset.measurable_sum _ fun i _ => (W.measurable_value (R i)).const_mul _
    change Measure.map (X ∘ Prod.fst) (P.prod ν) = _
    rw [← Measure.map_map hX measurable_fst, (measurePreserving_fst (μ := P) (ν := ν)).map_eq]
    exact W.gaussian n R a
  independentFuture := by
    intro t ht n R hR
    let X (ω : Ω) (i : Fin n) := W.value (R i) ω
    have hX : Measurable X := measurable_pi_lambda _ fun i => W.measurable_value (R i)
    have hI := W.independentFuture t ht n R hR
    rw [Indep_iff]
    intro A B hA hB
    obtain ⟨C, hC, rfl⟩ := measurableSet_comap.mp hB
    let D := X ⁻¹' C
    have hDm : MeasurableSet D := hX hC
    have hD : MeasurableSet[MeasurableSpace.comap X inferInstance] D :=
      measurableSet_comap.mpr ⟨C, hC, rfl⟩
    have hAm : MeasurableSet A := (F.withDiscreteSeeds hν).filtration.le _ _ hA
    have hB' : (fun (p : Ω × Seed) i => W.value (R i) p.1) ⁻¹' C = Prod.fst ⁻¹' D := rfl
    rw [hB']
    have hBD : (P.prod ν) (Prod.fst ⁻¹' D) = P D :=
      (measurePreserving_fst (μ := P) (ν := ν)).measure_preimage hDm.nullMeasurableSet
    rw [hBD, Measure.prod_apply_symm (hAm.inter (measurable_fst hDm)), Measure.prod_apply_symm hAm]
    have hfactor (e : Seed) :
        P ((fun ω => (ω, e)) ⁻¹' (A ∩ Prod.fst ⁻¹' D)) =
          P ((fun ω => (ω, e)) ⁻¹' A) * P D := by
      change P (((fun ω => (ω, e)) ⁻¹' A) ∩ D) = _
      exact (Indep_iff _ _ _).mp hI _ _
        ((measurableSet_discreteSeed_prod_iff (F.filtration t)).1 hA e) hD
    simp_rw [hfactor]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_right hAm)]

end SBM
