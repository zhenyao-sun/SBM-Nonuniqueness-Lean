import SBM.SelectionSampler

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators Topology

namespace SBM.SelectionSampler

open SBM.SelectionLimit

/-- One real uniform coordinate at each grid index. -/
abbrev GridUniforms (n : ℕ) := Fin n → ℝ

/-- Independent standard uniforms at the finitely many proposal times. -/
noncomputable def uniformGrid (n : ℕ) : Measure (GridUniforms n) :=
  Measure.pi fun _ : Fin n => standardUniform

instance (n : ℕ) : IsProbabilityMeasure (uniformGrid n) := by unfold uniformGrid; infer_instance

theorem uniform_coordinate (n : ℕ) (i : Fin n) :
    Measure.map (fun u : GridUniforms n => u i) (uniformGrid n) = standardUniform := by
  change (Measure.pi fun _ : Fin n => standardUniform).map (Function.eval i) = _
  rw [Measure.pi_map_eval]
  simp

theorem uniform_coordinates_independent (n : ℕ) :
    iIndepFun (fun (i : Fin n) (u : GridUniforms n) => u i) (uniformGrid n) := by
  exact iIndepFun_pi (μ := fun _ : Fin n => standardUniform) (X := fun _ => id)
    (fun _ => measurable_id.aemeasurable)

theorem uniform_coordinate_pair (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    Measure.map (fun u : GridUniforms n => (u i, u j)) (uniformGrid n) =
      standardUniform.prod standardUniform := by
  have hi : AEMeasurable (fun u : GridUniforms n => u i) (uniformGrid n) :=
    (measurable_pi_apply i).aemeasurable
  have hj : AEMeasurable (fun u : GridUniforms n => u j) (uniformGrid n) :=
    (measurable_pi_apply j).aemeasurable
  have h := (indepFun_iff_map_prod_eq_prod_map_map hi hj).1
    ((uniform_coordinates_independent n).indepFun hij)
  rwa [uniform_coordinate n i, uniform_coordinate n j] at h

/-- The real threshold interval for one profile. -/
def proposalUniforms (P : ProposalKernel) (w : WeightedProfile) : Set ℝ :=
  Ioc 0 (proposalCDF P w 1)

/-- The measurable occurrence event on fields and uniforms. -/
def gridPresent (P : ProposalKernel) {n : ℕ} (i : Fin n) :
    Set (FieldGrid n × GridUniforms n) := {z | z.2 i ∈ proposalUniforms P (z.1 i)}

/-- The proposal center at index `i`, with the inactive coordinate
ignored whenever the occurrence event fails. -/
noncomputable def gridCenter (P : ProposalKernel) {n : ℕ} (i : Fin n)
    (z : FieldGrid n × GridUniforms n) : ℝ :=
  generalizedInverse (proposalCDF P) (z.1 i, z.2 i)

section FixedProfiles

variable [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile]

private theorem centerSection_measurable (P : ProposalKernel) (w : WeightedProfile) :
    Measurable (fun u : ℝ => generalizedInverse (proposalCDF P) (w, u)) :=
  (proposalCenter_measurable P).comp (measurable_const.prodMk measurable_id)

/-- For a fixed field grid the full outcomes, including missing proposals,
are independent across the independent uniform coordinates. -/
theorem proposal_outcomes_independent (P : ProposalKernel) {n : ℕ} (w : FieldGrid n) :
    iIndepFun (fun (i : Fin n) (u : GridUniforms n) => proposalDraw (proposalCDF P) (w i, u i))
      (uniformGrid n) := by
  exact iIndepFun_pi (μ := fun _ : Fin n => standardUniform)
    (X := fun i u => proposalDraw (proposalCDF P) (w i, u))
    (fun _ => ((proposalOutcome_measurable P).comp (measurable_const.prodMk measurable_id)).aemeasurable)

omit [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile] in
/-- The probability of proposing at one index for a fixed field grid. -/
theorem grid_one_proposal_probability (P : ProposalKernel) {n : ℕ} (w : FieldGrid n) (i : Fin n) :
    (uniformGrid n).real {u | (w, u) ∈ gridPresent P i} = P.oneProposal (w i) := by
  have hA : MeasurableSet (proposalUniforms P (w i)) := measurableSet_Ioc
  have hsub : proposalUniforms P (w i) ⊆ Ioc 0 1 :=
    Ioc_subset_Ioc le_rfl (by rw [proposalCDF_one]; exact P.mass_le_one _)
  change ((uniformGrid n) ((fun u : GridUniforms n => u i) ⁻¹' proposalUniforms P (w i))).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply i) hA, uniform_coordinate n i, standardUniform,
    Measure.restrict_apply hA, inter_eq_left.mpr hsub, proposalUniforms,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (proposalCDF_nonneg P _ _), proposalCDF_one]

/-- Push forward the uniform product law restricted to both successful
draws. The resulting spatial measure is exactly the product of the
two proposal subprobability measures. -/
theorem grid_pair_proposal_measure (P : ProposalKernel) {n : ℕ} (w : FieldGrid n)
    {i j : Fin n} (hij : i ≠ j) :
    Measure.map (fun u => (gridCenter P i (w, u), gridCenter P j (w, u)))
      ((uniformGrid n).restrict {u | (w, u) ∈ gridPresent P i ∩ gridPresent P j}) =
      (spatialProposalMeasure P (w i)).prod (spatialProposalMeasure P (w j)) := by
  let g (u : GridUniforms n) := (u i, u j)
  let a (u : ℝ) := generalizedInverse (proposalCDF P) (w i, u)
  let b (u : ℝ) := generalizedInverse (proposalCDF P) (w j, u)
  let I := proposalUniforms P (w i)
  let J := proposalUniforms P (w j)
  have hg : Measurable g := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have ha : Measurable a := centerSection_measurable P (w i)
  have hb : Measurable b := centerSection_measurable P (w j)
  have hI : MeasurableSet I := measurableSet_Ioc
  have hJ : MeasurableSet J := measurableSet_Ioc
  change Measure.map (Prod.map a b ∘ g) ((uniformGrid n).restrict (g ⁻¹' (I ×ˢ J))) = _
  rw [← Measure.map_map (ha.prodMap hb) hg, ← Measure.restrict_map hg (hI.prod hJ)]
  have hp : (uniformGrid n).map g = standardUniform.prod standardUniform := uniform_coordinate_pair n hij
  rw [hp, ← Measure.prod_restrict, ← Measure.map_prod_map _ _ ha hb]
  change ((standardUniform.restrict I).map a).prod ((standardUniform.restrict J).map b) = _
  rw [show (standardUniform.restrict I).map a = _ from map_proposalCenter P (w i),
    show (standardUniform.restrict J).map b = _ from map_proposalCenter P (w j)]

omit [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile] in
private theorem proposal_density_measurable (P : ProposalKernel) (w : WeightedProfile) :
    Measurable (P.density w) := by
  have h : Continuous (fun x : ℝ => (w, x)) := continuous_const.prodMk continuous_id
  exact ((P.continuous_density).comp h).measurable

/-- The exact weighted pair expectation for a fixed field grid. This covers
spatial strip indicators and the fixed-grid inverse-power weights. -/
theorem grid_pair_proposal_integral (P : ProposalKernel) {n : ℕ} (w : FieldGrid n)
    {i j : Fin n} (hij : i ≠ j) (W : ℝ × ℝ → ℝ) (B : ℝ) (hW : Measurable W)
    (hB : ∀ z, ‖W z‖ ≤ B) :
    (∫ u in {u | (w, u) ∈ gridPresent P i ∩ gridPresent P j},
      W (gridCenter P i (w, u), gridCenter P j (w, u)) ∂uniformGrid n) =
        P.twoProposal W B hW hB (w i, w j) := by
  have hcenter' (k : Fin n) : Measurable (fun u : GridUniforms n => gridCenter P k (w, u)) :=
    (centerSection_measurable P (w k)).comp (measurable_pi_apply k)
  have hcenter : Measurable (fun u : GridUniforms n => (gridCenter P i (w, u), gridCenter P j (w, u))) :=
    (hcenter' i).prodMk (hcenter' j)
  rw [← integral_map hcenter.aemeasurable hW.aestronglyMeasurable, grid_pair_proposal_measure P w hij,
    ProposalKernel.twoProposal_apply]
  have hu : Measurable (fun x => ENNReal.ofReal (P.density (w i) x)) :=
    (proposal_density_measurable P (w i)).ennreal_ofReal
  have hv : Measurable (fun x => ENNReal.ofReal (P.density (w j) x)) :=
    (proposal_density_measurable P (w j)).ennreal_ofReal
  have hD : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (P.density (w i) z.1) * ENNReal.ofReal (P.density (w j) z.2)) :=
    (hu.comp measurable_fst).mul (hv.comp measurable_snd)
  rw [spatialProposalMeasure, spatialProposalMeasure, prod_withDensity hu hv,
    integral_withDensity_eq_integral_toReal_smul hD
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) W]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (P.nonneg _ _), smul_eq_mul]
  ring

end FixedProfiles

end SBM.SelectionSampler
