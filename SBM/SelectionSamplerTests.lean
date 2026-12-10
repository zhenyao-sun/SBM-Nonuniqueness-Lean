import SBM.SelectionSamplerLaw

open MeasureTheory Set Filter Finset
open scoped BigOperators MeasureTheory Topology

namespace SBM.SelectionSampler

open SBM.SelectionLimit SBM.SelectionPacking

/-- Extend the finite occurrence events to the natural-number domain of
the sequential selection recursion. -/
def sampledProposal (P : ProposalKernel) (n : ℕ) (i : ℕ) : Set (FieldGrid n × GridUniforms n) :=
  if hi : i < n then gridPresent P ⟨i, hi⟩ else ∅

/-- Extend the sampled spatial coordinates outside the proposal grid. -/
noncomputable def sampledLocation (P : ProposalKernel) (n : ℕ) (i : ℕ)
    (z : FieldGrid n × GridUniforms n) : ℝ :=
  if hi : i < n then gridCenter P ⟨i, hi⟩ z else 0

section Law

variable [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
variable {n : ℕ} [MeasurableSpace (FieldGrid n)] [OpensMeasurableSpace (FieldGrid n)]

theorem sampledProposal_measurable (P : ProposalKernel) (i : ℕ) :
    MeasurableSet (sampledProposal P n i) := by
  unfold sampledProposal
  split
  · exact gridPresent_measurable _ _
  · exact MeasurableSet.empty

theorem sampledLocation_measurable (P : ProposalKernel) (i : ℕ) :
    Measurable (sampledLocation P n i) := by
  unfold sampledLocation
  split
  · exact gridCenter_measurable _ _
  · exact measurable_const

variable {Q : Measure (FieldGrid n)} [IsProbabilityMeasure Q]

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
  [OpensMeasurableSpace (FieldGrid n)] in
private theorem integral_eq_of_conditional {f : FieldGrid n × GridUniforms n → ℝ}
    {g : FieldGrid n → ℝ}
    (h : (Q.prod (uniformGrid n))[f | fieldSigma (FieldGrid n) (GridUniforms n)] =ᵐ[Q.prod (uniformGrid n)]
      fun z => g z.1) :
    (∫ z, f z ∂Q.prod (uniformGrid n)) = ∫ w, g w ∂Q := by
  have hm : fieldSigma (FieldGrid n) (GridUniforms n) ≤ (inferInstance : MeasurableSpace _) :=
    measurable_fst.comap_le
  letI : IsFiniteMeasure ((Q.prod (uniformGrid n)).trim hm) := isFiniteMeasure_trim hm
  have hSF : SigmaFinite ((Q.prod (uniformGrid n)).trim hm) :=
    IsFiniteMeasure.toSigmaFinite _
  calc
    _ = ∫ z, (Q.prod (uniformGrid n))[f | fieldSigma (FieldGrid n) (GridUniforms n)] z
        ∂Q.prod (uniformGrid n) := (@integral_condExp _ ℝ _ _ (Q.prod (uniformGrid n)) f _ _ _ hm hSF).symm
    _ = ∫ z, g z.1 ∂Q.prod (uniformGrid n) := integral_congr_ae h
    _ = _ := by
      rw [integral_prod _ (integrable_condExp.congr h)]
      simp

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
  [MeasurableSpace (FieldGrid n)] [OpensMeasurableSpace (FieldGrid n)] in
private theorem gridMass_pointwise (P : ProposalKernel) (m : ℝ) (z : FieldGrid n × GridUniforms n) :
    gridMass m (gridProposals (sampledProposal P n) n z) =
      m * ∑ i : Fin n, (gridPresent P i).indicator (fun _ => (1 : ℝ)) z := by
  classical
  have h (i : Fin n) : (gridPresent P i).indicator (fun _ => (1 : ℝ)) z =
      (sampledProposal P n i).indicator (fun _ => (1 : ℝ)) z := by
    simp [sampledProposal, i.isLt]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (sampledProposal P n i).indicator (fun _ => (1 : ℝ)) z) n,
    gridMass, gridProposals]
  simp only [indicator_apply, ← sum_filter, sum_const, nsmul_eq_mul]
  ring

/-- Exact identification of expected proposed mass with the single-proposal
bounded test of the field law. -/
theorem integral_sampled_proposal_mass (P : ProposalKernel) (m : ℝ) :
    (∫ z, gridMass m (gridProposals (sampledProposal P n) n z) ∂Q.prod (uniformGrid n)) =
      ∫ w, gridProposalTest P n m w ∂Q := by
  simp_rw [gridMass_pointwise, gridProposalTest_apply, integral_const_mul]
  congr 1
  have hi (i : Fin n) : Integrable ((gridPresent P i).indicator (fun _ => (1 : ℝ)))
      (Q.prod (uniformGrid n)) := (integrable_const _).indicator (gridPresent_measurable P i)
  have hw (i : Fin n) : Integrable (fun w : FieldGrid n => P.oneProposal (w i)) Q := by
    have h := conditional_one_proposal P Q i
    exact (integrable_condExp.congr h).integral_prod_left
      |>.congr (ae_of_all _ fun w => by simp)
  rw [integral_finset_sum _ (fun i _ => hi i), integral_finset_sum _ (fun i _ => hw i)]
  exact sum_congr rfl fun i _ => integral_eq_of_conditional (conditional_one_proposal P Q i)

private noncomputable def pairTerm (P : ProposalKernel) (m β : ℝ) (i : Fin n) (j : Fin i.val) :
    FieldGrid n × GridUniforms n → ℝ :=
  let k : Fin n := j.castLT (j.isLt.trans i.isLt)
  (gridPresent P i ∩ gridPresent P k).indicator fun z =>
    pairEnergyWeight m β (i.val - j.val) (gridCenter P i z, gridCenter P k z)

private theorem pairTerm_integrable (P : ProposalKernel) {m β : ℝ} (hm : 0 < m) (hβ : 0 ≤ β)
    (i : Fin n) (j : Fin i.val) : Integrable (pairTerm P m β i j) (Q.prod (uniformGrid n)) := by
  let k : Fin n := j.castLT (j.isLt.trans i.isLt)
  have hmW : Measurable (fun z => pairEnergyWeight m β (i.val - j.val)
      (gridCenter P i z, gridCenter P k z)) :=
    (pairEnergyWeight_measurable _ _ _).comp ((gridCenter_measurable P i).prodMk (gridCenter_measurable P k))
  have hi : Integrable (fun z => pairEnergyWeight m β (i.val - j.val)
      (gridCenter P i z, gridCenter P k z)) (Q.prod (uniformGrid n)) :=
    (integrable_const ((2 * Real.sqrt m) ^ (-β))).mono' hmW.aestronglyMeasurable
      (ae_of_all _ fun z => pairEnergyWeight_bound hm hβ (Nat.sub_pos_of_lt j.isLt) _)
  exact hi.indicator ((gridPresent_measurable P i).inter (gridPresent_measurable P k))

private noncomputable def natPairTerm (P : ProposalKernel) (m β : ℝ) (i j : ℕ)
    (z : FieldGrid n × GridUniforms n) : ℝ :=
  (sampledProposal P n i ∩ sampledProposal P n j).indicator
    (fun z => gridDistance m (fun k => sampledLocation P n k z) i j ^ (-β)) z

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
  [MeasurableSpace (FieldGrid n)] [OpensMeasurableSpace (FieldGrid n)] in
private theorem pairTerm_eq_nat (P : ProposalKernel) {m β : ℝ} (hm : 0 ≤ m) (i : Fin n)
    (j : Fin i.val) (z : FieldGrid n × GridUniforms n) :
    pairTerm P m β i j z = natPairTerm P m β i j z := by
  let k : Fin n := j.castLT (j.isLt.trans i.isLt)
  have hA : gridPresent P i = sampledProposal P n i.val := by simp [sampledProposal, i.isLt]
  have hB : gridPresent P k = sampledProposal P n j.val := by
    rw [sampledProposal, dif_pos (j.isLt.trans i.isLt)]
    congr 1
  have hw := pairEnergyWeight_eq_gridDistance (β := β) hm (fun a => sampledLocation P n a z) j.isLt
  have hw' : pairEnergyWeight m β (i.val - j.val) (gridCenter P i z, gridCenter P k z) =
      gridDistance m (fun a => sampledLocation P n a z) i.val j.val ^ (-β) := by
    simpa only [sampledLocation, dif_pos i.isLt, dif_pos (j.isLt.trans i.isLt)] using hw
  change (gridPresent P i ∩ gridPresent P k).indicator
        (fun z => pairEnergyWeight m β (i.val - j.val) (gridCenter P i z, gridCenter P k z)) z = _
  rw [hA, hB, natPairTerm]
  classical
  simp only [indicator_apply]
  split
  · exact hw'
  · rfl

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
  [MeasurableSpace (FieldGrid n)] [OpensMeasurableSpace (FieldGrid n)] in
private theorem energy_pointwise (P : ProposalKernel) {m β : ℝ} (hm : 0 ≤ m)
    (z : FieldGrid n × GridUniforms n) :
    proposalEnergy (sampledProposal P n) (sampledLocation P n) n m β z =
      m ^ 2 * ∑ i : Fin n, ∑ j : Fin i.val, pairTerm P m β i j z := by
  classical
  simp_rw [pairTerm_eq_nat P hm]
  have hs : (∑ i : Fin n, ∑ j : Fin i.val, natPairTerm P m β i.val j.val z) =
      ∑ i ∈ range n, ∑ j ∈ range i, natPairTerm P m β i j z := by
    calc
      _ = ∑ i : Fin n, ∑ j ∈ range i.val, natPairTerm P m β i.val j z :=
        sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => natPairTerm P m β i.val j z) i.val
      _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range i, natPairTerm P m β i j z) n
  rw [hs, proposalEnergy, sum_orderedPairs, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hfilter : (range n).filter (· < i) = range i := by
    ext j
    simp only [mem_filter, Finset.mem_range] at *
    omega
  rw [hfilter, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change (sampledProposal P n i ∩ sampledProposal P n j).indicator (fun _ => m ^ 2) z *
      gridDistance m (fun k => sampledLocation P n k z) i j ^ (-β) =
    m ^ 2 * natPairTerm P m β i j z
  by_cases h : z ∈ sampledProposal P n i ∩ sampledProposal P n j
  · simp [natPairTerm, h]
  · simp [natPairTerm, h]

/-- Exact identification of expected proposal-pair energy with the
bounded continuous energy test of the field law. -/
theorem integral_sampled_proposal_energy (P : ProposalKernel) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 ≤ β) :
    (∫ z, proposalEnergy (sampledProposal P n) (sampledLocation P n) n m β z ∂Q.prod (uniformGrid n)) =
      ∫ w, gridEnergyTest P n hm hβ w ∂Q := by
  simp_rw [energy_pointwise P hm.le, gridEnergyTest_apply, integral_const_mul]
  congr 1
  let T (i : Fin n) (j : Fin i.val) : FieldGrid n → ℝ := fun w =>
    P.twoProposal (pairEnergyWeight m β (i.val - j.val)) ((2 * Real.sqrt m) ^ (-β))
      (pairEnergyWeight_measurable m β _)
      (pairEnergyWeight_bound hm hβ (Nat.sub_pos_of_lt j.isLt))
      (w i, w (j.castLT (j.isLt.trans i.isLt)))
  have hcond (i : Fin n) (j : Fin i.val) :
      (Q.prod (uniformGrid n))[pairTerm P m β i j | fieldSigma (FieldGrid n) (GridUniforms n)] =ᵐ[
        Q.prod (uniformGrid n)] fun z => T i j z.1 := by
    have hne : i ≠ j.castLT (j.isLt.trans i.isLt) := fun h => (Nat.ne_of_gt j.isLt) (congrArg Fin.val h)
    exact conditional_two_proposals P Q hne _ _ (pairEnergyWeight_measurable _ _ _)
      (pairEnergyWeight_bound hm hβ (Nat.sub_pos_of_lt j.isLt))
  have hi (i : Fin n) (j : Fin i.val) : Integrable (T i j) Q :=
    (integrable_condExp.congr (hcond i j)).integral_prod_left.congr (ae_of_all _ fun w => by simp)
  have hsum (i : Fin n) : Integrable (fun w => ∑ j : Fin i.val, T i j w) Q :=
    integrable_finset_sum _ fun j _ => hi i j
  have hsum' (i : Fin n) : Integrable (fun z => ∑ j : Fin i.val, pairTerm P m β i j z)
      (Q.prod (uniformGrid n)) := integrable_finset_sum _ fun j _ => pairTerm_integrable P hm hβ i j
  change (∫ z, ∑ i : Fin n, ∑ j : Fin i.val, pairTerm P m β i j z ∂Q.prod (uniformGrid n)) =
    ∫ w, ∑ i : Fin n, ∑ j : Fin i.val, T i j w ∂Q
  rw [integral_finset_sum _ (fun i _ => hsum' i), integral_finset_sum _ (fun i _ => hsum i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => pairTerm_integrable P hm hβ i j),
    integral_finset_sum _ (fun j _ => hi i j)]
  exact sum_congr rfl fun j _ => integral_eq_of_conditional (hcond i j)

/-- Apply the fixed-grid weak-limit bound to the realized sampler on each
field law times the finite product of standard uniforms. -/
theorem eventually_sampled_retention {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (FieldGrid n)} {μ : ProbabilityMeasure (FieldGrid n)}
    (hμ : Tendsto μs l (𝓝 μ)) (P : ProposalKernel) {m β K p : ℝ}
    (hm : 0 < m) (hβ : 0 ≤ β) (hK : 0 < K) (hp : 0 < p)
    (hProposed : p / 4 ≤ ∫ w, gridProposalTest P n m w ∂(μ : Measure (FieldGrid n)))
    (hEnergy : (∫ w, gridEnergyTest P n hm hβ w ∂(μ : Measure (FieldGrid n))) / K ≤ p / 16) :
    ∀ᶠ i in l, p / 8 ≤
      ∫ z, gridMass m (gridAccepted (sampledProposal P n) (sampledLocation P n) n m β K z)
        ∂(μs i : Measure (FieldGrid n)).prod (uniformGrid n) := by
  refine eventually_gridAccepted_ge_of_weak_limit hμ P hm hβ hK hp
    (fun i => (μs i : Measure (FieldGrid n)).prod (uniformGrid n)) (fun _ => inferInstance)
    (fun _ => sampledProposal P n) (fun _ => sampledLocation P n)
    (fun _ => sampledProposal_measurable P) (fun _ => sampledLocation_measurable P)
    ?_ ?_ hProposed hEnergy
  · exact fun i => integral_sampled_proposal_mass (Q := (μs i : Measure (FieldGrid n))) P m
  · exact fun i => integral_sampled_proposal_energy (Q := (μs i : Measure (FieldGrid n))) P hm hβ

end Law

end SBM.SelectionSampler
