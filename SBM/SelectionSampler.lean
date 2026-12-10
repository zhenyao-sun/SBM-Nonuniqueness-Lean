import SBM.SelectionLimit
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace SBM.SelectionSampler

open SBM.SelectionLimit SBM.SelectionPacking

/-- Positive uniforms up to the mass of the subprobability produce proposals. -/
def inverseDomain {S : Type*} (F : S → ℝ → ℝ) : Set (S × ℝ) :=
  {p | 0 < p.2 ∧ p.2 ≤ F p.1 1}

/-- The leftmost point whose cumulative mass reaches the uniform.
The coordinate is set to zero on the missing-proposal event. -/
noncomputable def generalizedInverse {S : Type*} (F : S → ℝ → ℝ) (p : S × ℝ) : ℝ := by
  classical
  exact if p ∈ inverseDomain F then sInf (Icc (-1 : ℝ) 1 ∩ {t | p.2 ≤ F p.1 t}) else 0

private theorem inverse_mem_threshold {S : Type*} {F : S → ℝ → ℝ}
    (hcont : ∀ w, Continuous (F w)) {p : S × ℝ} (hp : p ∈ inverseDomain F) :
    generalizedInverse F p ∈ Icc (-1 : ℝ) 1 ∩ {t | p.2 ≤ F p.1 t} := by
  classical
  rw [generalizedInverse, if_pos hp]
  exact (isClosed_Icc.inter (isClosed_le continuous_const (hcont p.1))).csInf_mem
    ⟨1, ⟨by norm_num, hp.2⟩⟩ ⟨-1, fun _ ht => ht.1.1⟩

theorem generalizedInverse_support {S : Type*} {F : S → ℝ → ℝ}
    (hcont : ∀ w, Continuous (F w)) {p : S × ℝ} (hp : p ∈ inverseDomain F) :
    generalizedInverse F p ∈ Icc (-1 : ℝ) 1 :=
  (inverse_mem_threshold hcont hp).1

/-- The inverse has exactly the specified cumulative law on its active
domain, even when the cumulative function has flat portions. -/
theorem generalizedInverse_le_iff {S : Type*} {F : S → ℝ → ℝ}
    (hcont : ∀ w, Continuous (F w)) (hmono : ∀ w, Monotone (F w))
    (hleft : ∀ w t, t ≤ -1 → F w t = 0) {p : S × ℝ} (hp : p ∈ inverseDomain F) (t : ℝ) :
    generalizedInverse F p ≤ t ↔ p.2 ≤ F p.1 t := by
  constructor
  · intro h
    exact (inverse_mem_threshold hcont hp).2.trans (hmono _ h)
  · intro h
    by_cases ht : 1 ≤ t
    · exact (generalizedInverse_support hcont hp).2.trans ht
    have ht' : -1 ≤ t := by
      by_contra! hneg
      rw [hleft _ _ hneg.le] at h
      exact hp.1.not_ge h
    classical
    rw [generalizedInverse, if_pos hp]
    exact csInf_le ⟨-1, fun _ hs => hs.1.1⟩ ⟨⟨ht', (lt_of_not_ge ht).le⟩, h⟩

theorem inverseDomain_measurable {S : Type*} [MeasurableSpace S] {F : S → ℝ → ℝ}
    (hm : ∀ t, Measurable (fun w => F w t)) : MeasurableSet (inverseDomain F) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd ((hm 1).comp measurable_fst))

theorem generalizedInverse_measurable {S : Type*} [MeasurableSpace S] {F : S → ℝ → ℝ}
    (hcont : ∀ w, Continuous (F w)) (hmono : ∀ w, Monotone (F w))
    (hleft : ∀ w t, t ≤ -1 → F w t = 0) (hm : ∀ t, Measurable (fun w => F w t)) :
    Measurable (generalizedInverse F) := by
  classical
  apply measurable_of_Iic
  intro t
  have heq : generalizedInverse F ⁻¹' Iic t =
    (inverseDomain F ∩ {p | p.2 ≤ F p.1 t}) ∪ ((inverseDomain F)ᶜ ∩ {p | 0 ≤ t}) := by
    ext p
    by_cases hp : p ∈ inverseDomain F
    · simpa [hp] using generalizedInverse_le_iff hcont hmono hleft hp t
    · simp [generalizedInverse, hp]
  rw [heq]
  exact ((inverseDomain_measurable hm).inter
    (measurableSet_le measurable_snd ((hm t).comp measurable_fst))).union
      ((inverseDomain_measurable hm).compl.inter (MeasurableSet.const _))

/-- Independent uniforms can be represented on the half-open interval,
which has the same Lebesgue law as the closed unit interval. -/
noncomputable def standardUniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure standardUniform :=
  ⟨by simp [standardUniform, Real.volume_Ioc]⟩

/-- The joint outcome records missing proposals separately from all spatial points. -/
abbrev ProposalOutcome := Unit ⊕ ℝ

/-- Sample a center or return the missing-proposal outcome. -/
noncomputable def proposalDraw {S : Type*} (F : S → ℝ → ℝ) (p : S × ℝ) : ProposalOutcome := by
  classical
  exact if p ∈ inverseDomain F then Sum.inr (generalizedInverse F p) else Sum.inl ()

theorem proposalDraw_measurable {S : Type*} [MeasurableSpace S] {F : S → ℝ → ℝ}
    (hcont : ∀ w, Continuous (F w)) (hmono : ∀ w, Monotone (F w))
    (hleft : ∀ w t, t ≤ -1 → F w t = 0) (hm : ∀ t, Measurable (fun w => F w t)) :
    Measurable (proposalDraw F) := by
  classical
  unfold proposalDraw
  exact Measurable.ite (inverseDomain_measurable hm)
    (measurable_inr.comp (generalizedInverse_measurable hcont hmono hleft hm)) measurable_const

theorem proposalDraw_missing_iff {S : Type*} (F : S → ℝ → ℝ) (p : S × ℝ) :
    proposalDraw F p = Sum.inl () ↔ p ∉ inverseDomain F := by
  classical
  by_cases hp : p ∈ inverseDomain F <;> simp [proposalDraw, hp]

/-- The missing outcome has the unused mass of the subprobability. -/
theorem standardUniform_missing {S : Type*} (F : S → ℝ → ℝ) (w : S)
    (h₀ : 0 ≤ F w 1) :
    standardUniform {u | proposalDraw F (w, u) = Sum.inl ()} =
      ENNReal.ofReal (1 - F w 1) := by
  have heq : {u | proposalDraw F (w, u) = Sum.inl ()} = (Ioc 0 (F w 1))ᶜ := by
    ext u
    exact proposalDraw_missing_iff F (w, u)
  rw [heq, standardUniform, Measure.restrict_apply measurableSet_Ioc.compl]
  have hset : (Ioc 0 (F w 1))ᶜ ∩ Ioc 0 1 = Ioc (F w 1) 1 := by
    ext u
    simp only [mem_inter_iff, mem_compl_iff, mem_Ioc]
    constructor
    · rintro ⟨h, hu, hu'⟩
      exact ⟨lt_of_not_ge fun h' => h ⟨hu, h'⟩, hu'⟩
    · rintro ⟨hu, hu'⟩
      exact ⟨fun h => hu.not_ge h.2, h₀.trans_lt hu, hu'⟩
  rw [hset, Real.volume_Ioc]

/-- On the successful uniforms the sampled spatial submeasure is determined
by the cumulative function. -/
theorem map_inverse_restrict_Iic {S : Type*} [MeasurableSpace S] {F : S → ℝ → ℝ}
    (hcont : ∀ w, Continuous (F w)) (hmono : ∀ w, Monotone (F w))
    (hleft : ∀ w t, t ≤ -1 → F w t = 0) (hm : ∀ t, Measurable (fun w => F w t))
    (w : S) (h₁ : F w 1 ≤ 1) (t : ℝ) (ht : F w t ≤ F w 1) :
    (Measure.map (fun u => generalizedInverse F (w, u)) (standardUniform.restrict (Ioc 0 (F w 1))))
        (Iic t) = ENNReal.ofReal (F w t) := by
  have hi : Measurable (fun u : ℝ => generalizedInverse F (w, u)) :=
    (generalizedInverse_measurable hcont hmono hleft hm).comp
    (measurable_const.prodMk measurable_id : Measurable (fun u : ℝ => (w, u)))
  rw [Measure.map_apply hi measurableSet_Iic,
    Measure.restrict_apply (hi measurableSet_Iic)]
  have heq : (fun u => generalizedInverse F (w, u)) ⁻¹' Iic t ∩ Ioc 0 (F w 1) = Ioc 0 (F w t) := by
    ext u
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨hb.1, (generalizedInverse_le_iff hcont hmono hleft hb t).1 ha⟩
    · intro hu
      have hp : (w, u) ∈ inverseDomain F := ⟨hu.1, hu.2.trans ht⟩
      exact ⟨(generalizedInverse_le_iff hcont hmono hleft hp t).2 hu.2, hp⟩
  rw [heq, standardUniform, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc le_rfl (ht.trans h₁)), Real.volume_Ioc, sub_zero]


/-- Lebesgue measure on the proposal window. -/
noncomputable def spatialWindow : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)

instance : IsFiniteMeasure spatialWindow :=
  ⟨by simp [spatialWindow, Real.volume_Icc]⟩

instance : NoAtoms spatialWindow := by unfold spatialWindow; infer_instance

/-- The unnormalized cumulative function of an archived proposal density. -/
noncomputable def proposalCDF (P : ProposalKernel) (w : WeightedProfile) (t : ℝ) : ℝ :=
  ∫ x in Iic t, P.density w x ∂spatialWindow

private theorem spatialDensity_integrable (P : ProposalKernel) (w : WeightedProfile) :
    Integrable (P.density w) spatialWindow := by
  have hh : Continuous fun x : ℝ => (w, x) := continuous_const.prodMk continuous_id
  exact (integrable_const P.cap).mono'
    ((P.continuous_density).comp hh).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (P.nonneg w x)]; exact P.density_le w x)

theorem proposalCDF_nonneg (P : ProposalKernel) (w : WeightedProfile) (t : ℝ) :
    0 ≤ proposalCDF P w t := integral_nonneg (P.nonneg w)

theorem proposalCDF_mono (P : ProposalKernel) (w : WeightedProfile) : Monotone (proposalCDF P w) :=
  fun _ _ h => setIntegral_mono_set (spatialDensity_integrable P w).integrableOn
    (ae_of_all _ (P.nonneg w)) (ae_of_all _ (Iic_subset_Iic.mpr h))

theorem proposalCDF_left (P : ProposalKernel) (w : WeightedProfile) {t : ℝ} (ht : t ≤ -1) :
    proposalCDF P w t = 0 := by
  have hnull : spatialWindow (Iic t) = 0 := by
    rw [spatialWindow, Measure.restrict_apply measurableSet_Iic]
    refine measure_mono_null ?_ (measure_singleton (-1 : ℝ))
    rintro x ⟨hx, hx'⟩
    exact mem_singleton_iff.mpr (le_antisymm (hx.trans ht) hx'.1)
  exact setIntegral_measure_zero _ hnull

theorem proposalCDF_one (P : ProposalKernel) (w : WeightedProfile) :
    proposalCDF P w 1 = P.oneProposal w := by
  rw [ProposalKernel.oneProposal_apply, proposalCDF, spatialWindow,
    Measure.restrict_restrict measurableSet_Iic,
    inter_eq_right.mpr fun _ hx => hx.2]

theorem proposalCDF_le_one (P : ProposalKernel) (w : WeightedProfile) (t : ℝ) :
    proposalCDF P w t ≤ proposalCDF P w 1 := by
  by_cases ht : t ≤ 1
  · exact proposalCDF_mono P w ht
  · rw [proposalCDF_one, ProposalKernel.oneProposal_apply, proposalCDF, spatialWindow,
      Measure.restrict_restrict measurableSet_Iic,
      inter_eq_right.mpr fun _ hx => hx.2.trans (le_of_not_ge ht)]

theorem proposalCDF_continuous (P : ProposalKernel) (w : WeightedProfile) :
    Continuous (proposalCDF P w) := by
  classical
  rw [continuous_iff_continuousAt]
  intro t
  have heq : proposalCDF P w =
      fun a => ∫ x, (Iic a).indicator (P.density w) x ∂spatialWindow := by
    funext a
    rw [proposalCDF, integral_indicator measurableSet_Iic]
  rw [heq]
  refine continuousAt_of_dominated (μ := spatialWindow)
    (F := fun a => (Iic a).indicator (P.density w)) (bound := fun _ => P.cap) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun a =>
      (spatialDensity_integrable P w).1.indicator measurableSet_Iic
  · exact Eventually.of_forall fun a => ae_of_all _ fun x => by
      simp only [indicator_apply]
      split
      · rw [Real.norm_of_nonneg (P.nonneg w x)]
        exact P.density_le w x
      · simpa using P.cap_nonneg
  · have hne : ∀ᵐ x ∂spatialWindow, x ≠ t := by simp [ae_iff]
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hxt | htx
    · refine (show ContinuousAt (fun _ : ℝ => P.density w x) t from continuousAt_const).congr ?_
      filter_upwards [lt_mem_nhds hxt] with a ha
      exact (indicator_of_mem (show x ∈ Iic a from ha.le) (P.density w)).symm
    · refine (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) t from continuousAt_const).congr ?_
      filter_upwards [gt_mem_nhds htx] with a ha
      exact (indicator_of_notMem (show x ∉ Iic a from ha.not_ge) (P.density w)).symm

theorem proposalCDF_continuous_profile (P : ProposalKernel) (t : ℝ) :
    Continuous (fun w => proposalCDF P w t) := by
  refine continuous_of_dominated (μ := spatialWindow.restrict (Iic t))
    (F := P.density) (bound := fun _ => P.cap) ?_ ?_ (integrable_const _) ?_
  · exact fun w => (spatialDensity_integrable P w).1.restrict
  · exact fun w => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (P.nonneg w x)]
      exact P.density_le w x
  · refine ae_of_all _ fun x => ?_
    have hh : Continuous (fun w : WeightedProfile => (w, x)) := continuous_id.prodMk continuous_const
    simpa only [Function.comp_apply] using (P.continuous_density).comp hh

/-- The spatial subprobability measure before adding the missing outcome. -/
noncomputable def spatialProposalMeasure (P : ProposalKernel) (w : WeightedProfile) : Measure ℝ :=
  spatialWindow.withDensity fun x => ENNReal.ofReal (P.density w x)

instance (P : ProposalKernel) (w : WeightedProfile) : IsFiniteMeasure (spatialProposalMeasure P w) :=
  isFiniteMeasure_withDensity_ofReal (spatialDensity_integrable P w).2

theorem spatialProposalMeasure_Iic (P : ProposalKernel) (w : WeightedProfile) (t : ℝ) :
    spatialProposalMeasure P w (Iic t) = ENNReal.ofReal (proposalCDF P w t) := by
  rw [spatialProposalMeasure, withDensity_apply _ measurableSet_Iic, proposalCDF,
    ofReal_integral_eq_lintegral_ofReal (spatialDensity_integrable P w).integrableOn
      (ae_of_all _ (P.nonneg w))]

section Profiles

variable [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile]

private theorem proposalCDF_measurable (P : ProposalKernel) (t : ℝ) :
    Measurable (fun w => proposalCDF P w t) := (proposalCDF_continuous_profile P t).measurable

theorem proposalCenter_measurable (P : ProposalKernel) :
    Measurable (generalizedInverse (proposalCDF P)) :=
  generalizedInverse_measurable (proposalCDF_continuous P) (proposalCDF_mono P)
    (fun w _ ht => proposalCDF_left P w ht) (proposalCDF_measurable P)

theorem proposalOutcome_measurable (P : ProposalKernel) :
    Measurable (proposalDraw (proposalCDF P)) :=
  proposalDraw_measurable (proposalCDF_continuous P) (proposalCDF_mono P)
    (fun w _ ht => proposalCDF_left P w ht) (proposalCDF_measurable P)

/-- Sampling with one standard uniform realizes the spatial density on the
event that a proposal occurs. -/
theorem map_proposalCenter (P : ProposalKernel) (w : WeightedProfile) :
    Measure.map (fun u => generalizedInverse (proposalCDF P) (w, u))
      (standardUniform.restrict (Ioc 0 (proposalCDF P w 1))) = spatialProposalMeasure P w := by
  apply Measure.ext_of_Iic
  intro t
  rw [spatialProposalMeasure_Iic]
  exact map_inverse_restrict_Iic (proposalCDF_continuous P) (proposalCDF_mono P)
    (fun w _ ht => proposalCDF_left P w ht) (proposalCDF_measurable P) w
    (by rw [proposalCDF_one]; exact P.mass_le_one w) t (proposalCDF_le_one P w t)

end Profiles

end SBM.SelectionSampler
