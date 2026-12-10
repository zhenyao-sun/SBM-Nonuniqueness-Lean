import SBM.TemperedLimitNonnegative
import SBM.TemperedJointSeparationTest
import SBM.RegularizedInitialData

open MeasureTheory Set Filter Topology

namespace SBM

open SBM.SelectionObservationPath SBM.SelectionUniformSeparationTest

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

/-- Fix a deterministic initial slice and zero negative-time slice of
the limit field so that predictability holds on the entire domain. -/
noncomputable def tentLimitField (μ : Measure TemperedJointLawSpace) (j : Fin 2) :
    Field (TemperedLimitSample μ) :=
  fun q t x => if 0 < t then (temperedJointField j q).testedValue t x else
    if 0 ≤ t then tent x else 0

theorem predictable_tentLimitField (μ : Measure TemperedJointLawSpace) (j : Fin 2) :
    Measurable[(temperedLimitBasis μ).predictable]
      (fun p : TemperedLimitSample μ × SpaceTime => tentLimitField μ j p.1 p.2.1 p.2.2) := by
  classical
  let F := temperedLimitBasis μ
  have hPos : MeasurableSet[F.predictable] {p : TemperedLimitSample μ × SpaceTime | 0 < p.2.1} := by
    simpa using F.predictable_spaceTime (B := univ) MeasurableSet.univ
  have hDet := F.predictable_deterministic (fun p => tent p.2)
    (continuous_tent.measurable.comp measurable_snd)
  have hm : Measurable[F.predictable] (fun z : TemperedLimitSample μ × SpaceTime =>
      if 0 < z.2.1 then (if 0 < z.2.1 then (temperedJointField j z.1).testedValue z.2.1 z.2.2 else 0)
      else if 0 ≤ z.2.1 then tent z.2.2 else 0) :=
    Measurable.ite (p := fun z => 0 < z.2.1) hPos (predictable_temperedJointField μ j) hDet
  have he : (fun z : TemperedLimitSample μ × SpaceTime => tentLimitField μ j z.1 z.2.1 z.2.2) =
      fun z => if 0 < z.2.1 then (if 0 < z.2.1 then (temperedJointField j z.1).testedValue z.2.1 z.2.2 else 0)
        else if 0 ≤ z.2.1 then tent z.2.2 else 0 := by
    funext z
    by_cases hz : 0 < z.2.1 <;> simp [tentLimitField, hz]
  exact he ▸ hm

theorem ae_tentLimitField_eq (μ : Measure TemperedJointLawSpace) (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x) :
    ∀ᵐ q : TemperedLimitSample μ ∂μ.completion, ∀ t ≥ 0, ∀ x,
      tentLimitField μ j q t x = (temperedJointField j q).testedValue t x := by
  have hInitial : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ x, (temperedJointField j q).testedValue 0 x = tent x :=
    (measurePreserving_temperedLimitSample μ).quasiMeasurePreserving.tendsto_ae.eventually hInit
  filter_upwards [hInitial] with q hq t ht x
  rcases ht.eq_or_lt with e | h
  · subst t
    simpa [tentLimitField] using (hq x).symm
  · exact if_pos h

theorem HasTentPointwiseMildEquations.isSolution_of_path_moments
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    (hMom : ∀ T > 0, ∀ κ > 0, ∀ p : ℝ, 1 ≤ p →
      Integrable (fun q => weightedSup κ T (temperedJointField j q).testedValue ^ p) μ) :
    letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
    IsSolution W.walshIntegral tent (tentLimitField μ j) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  have hEq := ae_tentLimitField_eq μ j hInit
  refine ⟨predictable_tentLimitField μ j, ?_, ?_, ?_⟩
  · filter_upwards [hEq, hNonneg] with q he hn
    let U := (temperedJointField j q).testedValue
    have hU : TemperedPath U := by
      unfold U TemperedPathSpace.testedValue
      exact (temperedJointField j q).temperedPath
    refine ⟨?_, fun t ht x => (he t ht x).symm ▸ hn t ht x, fun x => by simp [tentLimitField]⟩
    refine ⟨fun t ht => (hU.1 t ht).congr (fun x => (he t ht x).symm), ?_, ?_⟩
    · intro t ht κ hκ
      have e : tentLimitField μ j q t = U t := funext (he t ht)
      rw [e]
      exact hU.2.1 t ht κ hκ
    · intro t ht κ hκ ε hε
      obtain ⟨d, hd, H⟩ := hU.2.2 t ht κ hκ ε hε
      refine ⟨d, hd, fun s hs hst x => ?_⟩
      simpa only [he s hs, he t ht] using H s hs hst x
  · intro T hT κ hκ p hp
    have hi := (measurePreserving_temperedLimitSample μ).integrable_comp_of_integrable
      (hMom T hT κ hκ p hp)
    apply hi.congr
    filter_upwards [hEq] with q hq
    change weightedSup κ T (temperedJointField j q).testedValue ^ p =
      weightedSup κ T (tentLimitField μ j q) ^ p
    apply congrArg (fun x : ℝ => x ^ p)
    unfold weightedSup
    congr 1
    ext z
    simp only [weight, hq z.1 z.1.property.1]
  · intro t ht x
    obtain ⟨g, hg, hi⟩ := hMild j t ht x
    refine ⟨g, hg.trans ?_, ?_⟩
    · funext z
      unfold convolutionIntegrand
      split
      · rename_i h
        simp [tentLimitField, h.1]
      · rfl
    · simpa only [tentLimitField, if_pos ht] using hi

/-- Separation of the bounded rectangle test transfers to the predictable
representatives on the completed common-noise basis. -/
theorem not_indistinguishable_tentLimitField_of_positive_test
    (μ : Measure TemperedJointLawSpace) {K : ℝ} (hK : 0 ≤ K)
    (hPos : 0 < ∫ q, boundedObservationTest observationMeasure K hK
      (temperedJointObservation q) ∂μ) :
    ¬ Indistinguishable μ.completion (tentLimitField μ 0) (tentLimitField μ 1) := by
  intro hEq
  have hz : (fun q : TemperedLimitSample μ => boundedObservationTest observationMeasure K hK
      (temperedJointObservation q)) =ᵐ[μ.completion] 0 := by
    filter_upwards [hEq] with q he
    have hObs : observeTemperedPath q.1 = observeTemperedPath q.2.1 := by
      ext p
      have hp : 0 < p.val.1 := zero_lt_one.trans_le p.property.1.1
      simpa only [tentLimitField, if_pos hp, temperedJointField, show (1 : Fin 2) ≠ 0 by decide]
        using he p.val.1 hp.le p.val.2
    change min (observationDistance observationMeasure (observeTemperedPath q.1, observeTemperedPath q.2.1)) K = 0
    simp only [observationDistance, hObs, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), min_eq_left hK]
  let f (q : TemperedJointLawSpace) :=
    boundedObservationTest observationMeasure K hK (temperedJointObservation q)
  have hf : Continuous f :=
    (boundedObservationTest observationMeasure K hK).continuous.comp temperedJointObservation.continuous
  have hid := measurePreserving_temperedLimitSample μ
  have hmap := integral_map (μ := μ.completion) hid.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hid.map_eq] at hmap
  change (∫ q, f q ∂μ) = (∫ q : TemperedLimitSample μ, f q ∂μ.completion) at hmap
  have hzero : (∫ q : TemperedLimitSample μ, f q ∂μ.completion) = 0 :=
    (integral_congr_ae hz).trans (integral_zero _ _)
  change 0 < ∫ q, f q ∂μ at hPos
  rw [hmap, hzero] at hPos
  exact (lt_irrefl 0) hPos

end SBM
