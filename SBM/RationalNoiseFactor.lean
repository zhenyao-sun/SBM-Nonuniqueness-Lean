import SBM.JointRationalFuturePhase
import SBM.RationalSpatialL2
import SBM.SpatialNoiseOperator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

open MeasureTheory Set Filter Function Topology
open scoped ENNReal

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

noncomputable def rationalIntervalObservations (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (z : BrownianCoordinatePathSpace) (k : ℕ) : ℝ :=
  (RationalNoiseInterval.mk k s t hs hst).increment z

noncomputable def rationalIntervalInformation (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    MeasurableSpace BrownianCoordinatePathSpace :=
  MeasurableSpace.comap (rationalIntervalObservations s t hs hst) inferInstance

theorem rationalIntervalInformation_le (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    rationalIntervalInformation s t hs hst ≤ (inferInstance : MeasurableSpace BrownianCoordinatePathSpace) := by
  have hm : Measurable (rationalIntervalObservations s t hs hst) :=
    measurable_pi_lambda _ fun k => (RationalNoiseInterval.mk k s t hs hst).continuous_increment.measurable
  exact hm.comap_le

/-- All rectangle coordinates of white noise are measurable functions of
its continuous rational spatial coordinates, modulo null sets. -/
theorem WhiteNoise.exists_rectangleRead_from_rationalPaths (W : WhiteNoise F)
    (B : Ω → BrownianCoordinatePathSpace) (hB : W.HasRationalSpatialNoisePaths B) :
    ∃ read : Rectangle → BrownianCoordinatePathSpace → ℝ,
      ∀ r, ((fun ω => read r (B ω)) =ᵐ[P] W.value r) ∧
        Measurable[rationalIntervalInformation r.start r.stop r.nonneg_start r.start_le_stop] (read r) := by
  let hMap : MeasurePreserving B P (P.map B) := ⟨hB.1, rfl⟩
  let J : Lp ℝ 2 (P.map B) →ₗ[ℝ] Lp ℝ 2 P := Lp.compMeasurePreservingₗ ℝ B hMap
  let S {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Submodule ℝ (Lp ℝ 2 (P.map B)) :=
    lpMeas ℝ ℝ (rationalIntervalInformation s t hs hst) 2 (P.map B)
  have hAll {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (v : Lp ℝ 2 (volume : Measure ℝ)) :
      W.spatialNoiseOperator hs hst v ∈ (S hs hst).map J := by
    letI : Fact (rationalIntervalInformation s t hs hst ≤ (inferInstance : MeasurableSpace BrownianCoordinatePathSpace)) :=
      ⟨rationalIntervalInformation_le s t hs hst⟩
    have hClosed : IsClosed (((S hs hst).map J : Submodule ℝ (Lp ℝ 2 P)) : Set (Lp ℝ 2 P)) := by
      rw [Submodule.map_coe, Set.image_eq_range]
      haveI : CompleteSpace (S hs hst) :=
        inferInstanceAs (CompleteSpace (lpMeas ℝ ℝ (rationalIntervalInformation s t hs hst) 2 (P.map B)))
      have hi : Isometry (fun g : S hs hst => J g) :=
        (Lp.isometry_compMeasurePreserving hMap).comp (isometry_subtype_coe)
      exact hi.isUniformInducing.isComplete_range.isClosed
    have hRational (a b : ℚ) : W.spatialNoiseOperator hs hst (rationalIocL2 a b) ∈ (S hs hst).map J := by
      obtain ⟨k, hk⟩ := surjective_rationalSpatialEndpoints (a, b)
      let r : RationalNoiseInterval := ⟨k, s, t, hs, hst⟩
      have he : W.spatialNoiseOperator hs hst (rationalIocL2 a b) =ᵐ[P] r.increment ∘ B := by
        have hsp : r.rectangle.spatial = Ioc (a : ℝ) (b : ℝ) := by
          change Ioc ((rationalSpatialEndpoints k).1 : ℝ) ((rationalSpatialEndpoints k).2 : ℝ) = _
          rw [hk]
        have hw :
            rationalIocL2 a b = indicatorConstLp 2 r.rectangle.measurable_spatial r.rectangle.finite_spatial.ne 1 := by
          apply Lp.ext
          have h₁ : (rationalIocL2 a b : ℝ → ℝ) =ᵐ[(volume : Measure ℝ)]
              (Ioc (a : ℝ) (b : ℝ)).indicator (fun _ => 1) := indicatorConstLp_coeFn
          have h₂ : (indicatorConstLp 2 r.rectangle.measurable_spatial r.rectangle.finite_spatial.ne
              (1 : ℝ) : ℝ → ℝ) =ᵐ[(volume : Measure ℝ)]
              r.rectangle.spatial.indicator (fun _ => 1) := indicatorConstLp_coeFn
          exact h₁.trans ((EventuallyEq.of_eq (congrArg (fun S : Set ℝ => S.indicator (fun _ => (1 : ℝ))) hsp.symm)).trans h₂.symm)
        rw [hw]
        exact (W.spatialNoiseOperator_ae_eq_value r.rectangle).trans
          (hB.2.2.2 k s t hs hst).symm
      have hg : MemLp r.increment 2 (P.map B) :=
        (memLp_map_measure_iff r.continuous_increment.measurable.aestronglyMeasurable hB.1.aemeasurable).2
          (memLp_congr_ae he |>.mp (Lp.memLp _))
      refine ⟨hg.toLp _, ?_, Lp.ext ?_⟩
      · apply mem_lpMeas_iff_aestronglyMeasurable.mpr
        have hm : Measurable[rationalIntervalInformation s t hs hst] r.increment :=
          (measurable_pi_apply k).comp
            (show Measurable[rationalIntervalInformation s t hs hst]
              (rationalIntervalObservations s t hs hst) from Measurable.of_comap_le le_rfl)
        exact hm.stronglyMeasurable.aestronglyMeasurable.congr hg.coeFn_toLp.symm
      exact (Lp.coeFn_compMeasurePreserving (hg.toLp _) hMap).trans
        (((hg.coeFn_toLp).comp_tendsto hMap.quasiMeasurePreserving.tendsto_ae).trans he.symm)
    have hSpan : Submodule.span ℝ (range fun p : ℚ × ℚ => rationalIocL2 p.1 p.2) ≤
        ((S hs hst).map J).comap (W.spatialNoiseOperator hs hst).toLinearMap :=
      Submodule.span_le.mpr (fun _ ⟨p, hp⟩ => hp ▸ hRational p.1 p.2)
    have hv : v ∈ (Submodule.span ℝ (range fun p : ℚ × ℚ => rationalIocL2 p.1 p.2)).topologicalClosure :=
      by rw [rationalIocL2_span_closure_eq_top]; exact Submodule.mem_top
    have hmem := map_mem_closure (W.spatialNoiseOperator hs hst).continuous hv
      (fun x hx => show W.spatialNoiseOperator hs hst x ∈ (S hs hst).map J from hSpan hx)
    change W.spatialNoiseOperator hs hst v ∈ ((S hs hst).map J : Set (Lp ℝ 2 P))
    simpa only [hClosed.closure_eq] using hmem
  have hRead (r : Rectangle) : ∃ g : Lp ℝ 2 (P.map B),
      ((fun ω => g (B ω)) =ᵐ[P] W.value r) ∧
        AEStronglyMeasurable[rationalIntervalInformation r.start r.stop r.nonneg_start r.start_le_stop] g
          (P.map B) := by
    obtain ⟨g, hmem, hg⟩ := hAll r.nonneg_start r.start_le_stop
      (indicatorConstLp 2 r.measurable_spatial r.finite_spatial.ne 1)
    refine ⟨g, (Lp.coeFn_compMeasurePreserving g hMap).symm.trans ?_,
      mem_lpMeas_iff_aestronglyMeasurable.mp hmem⟩
    rw [show Lp.compMeasurePreserving B hMap g = _ from hg]
    exact W.spatialNoiseOperator_ae_eq_value r
  let g (r : Rectangle) := (hRead r).choose
  let hg (r : Rectangle) := (hRead r).choose_spec
  refine ⟨fun r => (hg r).2.mk (g r), ?_⟩
  intro r
  exact ⟨(((hg r).2.ae_eq_mk).symm.comp_tendsto hMap.quasiMeasurePreserving.tendsto_ae).trans (hg r).1,
    (hg r).2.stronglyMeasurable_mk.measurable⟩

end SBM
