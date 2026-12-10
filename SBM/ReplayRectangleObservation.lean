import SBM.ScalarReplayRectangleSeparation
import SBM.TemperedJointSeparationTest

open Filter Function MeasureTheory Set
open SBM.SelectionObservationPath SBM.SelectionUniformSeparationTest

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- The rectangle distance used by the weak limit is the integral of
the squared difference of the original fields on that rectangle. -/
noncomputable def replayRectangleDistance {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (u v : Field Ω) : ℝ :=
  ∫ p : Ω × SpaceTime, (u p.1 p.2.1 p.2.2 - v p.1 p.2.1 p.2.2)^2
    ∂P.prod separationRectangleMeasure

theorem replayRectangleDistance_nonneg {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (u v : Field Ω) : 0 ≤ replayRectangleDistance P u v :=
  integral_nonneg fun _ => sq_nonneg _

theorem observation_rectangle_measure_map :
    observationMeasure.map (Subtype.val : observationRectangle → SpaceTime) = separationRectangleMeasure := by
  rw [observationMeasure,map_comap_subtype_coe measurable_observationRectangle,observationRectangle,
    Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict]
  congr 1
  exact Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm

theorem replayRectangleDistance_eq_observation
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (A B : Ω → TemperedPathSpace) (C : Ω → BrownianCoordinatePathSpace)
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (u v : Field Ω)
    (hu : Measurable (fun p : Ω × SpaceTime => u p.1 p.2.1 p.2.2))
    (hv : Measurable (fun p : Ω × SpaceTime => v p.1 p.2.1 p.2.2))
    (hL₂ : Integrable (fun p : Ω × SpaceTime => (u p.1 p.2.1 p.2.2-v p.1 p.2.1 p.2.2)^2)
      (P.prod separationRectangleMeasure))
    (hVersionU : ∀ t > 0, ∀ x, (fun ω => (A ω).testedValue t x) =ᵐ[P] fun ω => u ω t x)
    (hVersionV : ∀ t > 0, ∀ x, (fun ω => (B ω).testedValue t x) =ᵐ[P] fun ω => v ω t x) :
    let Q := P.map (fun ω => (A ω,B ω,C ω))
    (∫ q, observationDistance observationMeasure (temperedJointObservation q) ∂Q) =
      replayRectangleDistance P u v := by
  intro Q
  let Z (ω : Ω) : TemperedJointLawSpace := (A ω,B ω,C ω)
  have hZ : Measurable Z := hA.prodMk (hB.prodMk hC)
  have hF : Continuous (fun q : TemperedJointLawSpace =>
      observationDistance observationMeasure (temperedJointObservation q)) := by
    unfold observationDistance
    fun_prop
  change (∫ q, _ ∂P.map Z) = _
  rw [integral_map hZ.aemeasurable hF.aestronglyMeasurable]
  simp only [Function.comp_apply,observationDistance_eq]
  let f (p : Ω × observationRectangle) :=
    ((A p.1).testedValue p.2.val.1 p.2.val.2-(B p.1).testedValue p.2.val.1 p.2.val.2)^2
  let g (p : Ω × SpaceTime) := (u p.1 p.2.1 p.2.2-v p.1 p.2.1 p.2.2)^2
  let read (p : Ω × observationRectangle) : Ω × SpaceTime := (p.1,p.2.val)
  have hread : MeasurePreserving read (P.prod observationMeasure) (P.prod separationRectangleMeasure) :=
    (MeasurePreserving.id P).prod ⟨measurable_subtype_coe,observation_rectangle_measure_map⟩
  have hfm : Measurable f :=
    (((TemperedPathSpace.continuous_testedValue.measurable.comp
      ((hA.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))).sub
      (TemperedPathSpace.continuous_testedValue.measurable.comp
      ((hB.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)))).pow_const 2)
  have hMeas : MeasurableSet {p : Ω × observationRectangle | f p = g (read p)} :=
    measurableSet_eq_fun hfm (((hu.sub hv).pow_const 2).comp hread.measurable)
  have hEq : f =ᵐ[P.prod observationMeasure] g ∘ read := by
    apply (Measure.ae_prod_iff_ae_ae hMeas).2
    rw [Measure.ae_ae_comm hMeas]
    apply ae_of_all
    intro x
    have ht : 0 < x.val.1 := zero_lt_one.trans_le x.property.1.1
    filter_upwards [hVersionU x.val.1 ht x.val.2,hVersionV x.val.1 ht x.val.2] with ω huω hvω
    simp only [f,g,read,huω,hvω,mem_setOf_eq]
  have hI : Integrable f (P.prod observationMeasure) :=
    (hread.integrable_comp_of_integrable hL₂).congr hEq.symm
  change (∫ ω, ∫ x, f (ω,x) ∂observationMeasure ∂P) = _
  rw [← integral_prod f hI,integral_congr_ae hEq]
  have hMap := integral_map (μ := P.prod observationMeasure) hread.measurable.aemeasurable
    (f := g) (show AEStronglyMeasurable g ((P.prod observationMeasure).map read) by
      rw [hread.map_eq]
      exact ((hu.sub hv).pow_const 2).aestronglyMeasurable)
  rw [hread.map_eq] at hMap
  exact hMap.symm

end SBM
