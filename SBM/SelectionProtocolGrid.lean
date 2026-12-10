import SBM.SelectionSamplerTests
import SBM.SelectionSourceBudget
import Mathlib.Probability.HasLaw

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators Topology ENNReal

namespace SBM.SelectionProtocolGrid

open SBM.SelectionPacking SBM.SelectionSampler SBM.SelectionLimit

/-- A decision depends only on proposals and costs processed so far. -/
theorem accepted_eq_of_prefix {P Q : Finset ℕ} {c d : ℕ → ℕ → ℝ} (K : ℝ)
    {n : ℕ} (hP : ∀ j < n, j ∈ P ↔ j ∈ Q)
    (hc : ∀ j < n, ∀ k < j, c j k = d j k) :
    accepted P c K n = accepted Q d K n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (fun j hj => hP j hj.step) (fun j hj => hc j hj.step)
    have hcost : (∑ j ∈ accepted Q d K n, c n j) =
        ∑ j ∈ accepted Q d K n, d n j :=
      sum_congr rfl fun j hj => hc n (Nat.lt_succ_self _) j (lt_of_mem_accepted hj)
    simp only [accepted, hp, hP n (Nat.lt_succ_self _), hcost]

/-- Selection at a grid index can be read off immediately after processing
that index. The rest of the grid can be filled arbitrarily. -/
theorem gridAccepted_mem_of_prefix {Ω : Type*} {A B : ℕ → Set Ω}
    {x y : ℕ → Ω → ℝ} {n i : ℕ} (hi : i < n) (m β K : ℝ) (ω : Ω)
    (hA : ∀ j ≤ i, ω ∈ A j ↔ ω ∈ B j)
    (hx : ∀ j ≤ i, x j ω = y j ω) :
    i ∈ gridAccepted A x n m β K ω ↔ i ∈ gridAccepted B y n m β K ω := by
  have h := accepted_eq_of_prefix (n := i + 1) (P := gridProposals A n ω)
    (Q := gridProposals B n ω)
    (c := fun a b => m * gridDistance m (fun j => x j ω) a b ^ (-β))
    (d := fun a b => m * gridDistance m (fun j => y j ω) a b ^ (-β)) K
    (by intro j hj; simp [gridProposals, hA j (Nat.le_of_lt_succ hj)])
    (by
      intro a ha b hb
      simp only [gridDistance, hx a (Nat.le_of_lt_succ ha), hx b (hb.trans ha |> Nat.le_of_lt_succ)])
  unfold gridAccepted
  have hp (P : Finset ℕ) (c : ℕ → ℕ → ℝ) :
      i ∈ accepted P c K (i + 1) ↔ i ∈ accepted P c K n := by
    rw [mem_accepted_prefix (Nat.succ_le_of_lt hi)]
    simp
  rw [← hp, ← hp, h]


/-- At proposal time the selection event is measurable in any sigma
algebra carrying the proposal flags and centers up to that time. -/
theorem selectionEvent_measurable_at_start {Ω : Type*} {g : MeasurableSpace Ω}
    {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ} {n i : ℕ} (hi : i < n) (m β K : ℝ)
    (hA : ∀ j ≤ i, MeasurableSet[g] (A j))
    (hx : ∀ j ≤ i, @Measurable Ω ℝ g _ (x j)) :
    MeasurableSet[g] {ω | i ∈ gridAccepted A x n m β K ω} := by
  let B := fun j => if j ≤ i then A j else ∅
  let y := fun j => if j ≤ i then x j else fun _ => 0
  have hB (j : ℕ) : MeasurableSet[g] (B j) := by
    by_cases h : j ≤ i
    · simpa [B, h] using hA j h
    · simp [B, h]
  have hy (j : ℕ) : @Measurable Ω ℝ g _ (y j) := by
    by_cases h : j ≤ i
    · simpa [y, h] using hx j h
    · simp [y, h]
  have heq : {ω | i ∈ gridAccepted A x n m β K ω} =
      {ω | i ∈ gridAccepted B y n m β K ω} := by
    ext ω
    exact gridAccepted_mem_of_prefix hi m β K ω
      (fun j hj => by simp [B, hj]) (fun j hj => by simp [y, hj])
  rw [heq]
  exact @gridAccepted_measurable Ω g B y hB hy n m β K i

/-- Retained expected mass in the proposal proof is the exact sum of
selection probabilities needed by the finite-sign protocol. -/
theorem integral_gridAccepted_eq_frequency {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {A : ℕ → Set Ω} {x : ℕ → Ω → ℝ}
    (hA : ∀ j, MeasurableSet (A j)) (hx : ∀ j, Measurable (x j)) (n : ℕ) (m β K : ℝ) :
    (∫ ω, gridMass m (gridAccepted A x n m β K ω) ∂Q) =
      m * ∑ i : Fin n, Q.real {ω | i.val ∈ gridAccepted A x n m β K ω} := by
  classical
  let S := gridAccepted A x n m β K
  let I := fun i : ℕ => {ω | i ∈ S ω}
  have hI (i : ℕ) : MeasurableSet (I i) := gridAccepted_measurable hA hx n m β K i
  have hpoint (ω : Ω) : gridMass m (S ω) =
      m * ∑ i : Fin n, (I i.val).indicator (fun _ => (1 : ℝ)) ω := by
    have hS : (range n).filter (fun j => j ∈ S ω) = S ω := by
      ext j
      simp only [mem_filter, Finset.mem_range]
      exact ⟨And.right, fun hj => ⟨lt_of_mem_accepted hj, hj⟩⟩
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (I j).indicator (fun _ => (1 : ℝ)) ω) n, gridMass]
    simp only [I, indicator_apply, mem_setOf_eq, ← sum_filter, hS, sum_const, nsmul_eq_mul, mul_one]
    ring
  change (∫ ω, gridMass m (S ω) ∂Q) = m * ∑ i : Fin n, Q.real (I i.val)
  simp_rw [hpoint, integral_const_mul]
  rw [integral_finset_sum _ (fun i _ => (integrable_const (1 : ℝ)).indicator (hI i.val))]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [integral_indicator (hI i.val), setIntegral_const, smul_eq_mul, mul_one]

/-- Selections are measurable on the archived field-grid and uniform
product space, and can be pulled back along the actual initial state. -/
def sampledSelection (P : ProposalKernel) {n : ℕ} (m β K : ℝ) (i : Fin n) :
    Set (FieldGrid n × GridUniforms n) :=
  {z | i.val ∈ gridAccepted (sampledProposal P n) (sampledLocation P n) n m β K z}

/-- An owned interval inherits its spatial support from the active
generalized inverse. Missing proposals never supply a source center. -/
theorem sampledSelection_center_mem (P : ProposalKernel) {n : ℕ} (m β K : ℝ)
    {i : Fin n} {z : FieldGrid n × GridUniforms n} (h : z ∈ sampledSelection P m β K i) :
    sampledLocation P n i.val z ∈ Icc (-1 : ℝ) 1 := by
  have hi : i.val ∈ gridProposals (sampledProposal P n) n z :=
    mem_proposals_of_mem_accepted h
  have ha : z ∈ gridPresent P i := by
    simpa [gridProposals, Finset.mem_range, sampledProposal, i.isLt] using hi
  rw [sampledLocation, dif_pos i.isLt, gridCenter]
  exact generalizedInverse_support (proposalCDF_continuous P) ha

/-- Fill the sourced history's packing input by the original
acceptance decisions, without imposing a new packing hypothesis. -/
theorem gridAccepted_costs {Ω : Type*} (A : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (n : ℕ) (m β K : ℝ) (ω : Ω) :
    ∀ i ∈ gridAccepted A x n m β K ω,
      (∑ j ∈ (gridAccepted A x n m β K ω).filter (· < i),
        m * gridDistance m (fun k => x k ω) i j ^ (-β)) ≤ K := by
  intro i hi
  exact ((mem_accepted_iff (lt_of_mem_accepted hi)).mp hi).2

section SamplerLaw

variable [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
variable {n : ℕ} [MeasurableSpace (FieldGrid n)] [OpensMeasurableSpace (FieldGrid n)]

theorem sampledSelection_measurable (P : ProposalKernel) (m β K : ℝ) (i : Fin n) :
    MeasurableSet (sampledSelection P m β K i) :=
  gridAccepted_measurable (sampledProposal_measurable P) (sampledLocation_measurable P) n m β K i.val

/-- Under the exact joint field-grid and uniform law, the scalar
retention estimate gives the protocol's frequency on the actual base
space. In particular no continuity of the acceptance rule is used. -/
theorem sampled_frequency_of_law {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω}
    {Q : Measure (FieldGrid n)} [IsProbabilityMeasure Q]
    {Z : Ω → FieldGrid n × GridUniforms n}
    (hZ : HasLaw Z (Q.prod (uniformGrid n)) R)
    (P : ProposalKernel) (m β K : ℝ) :
    (∫ z, gridMass m (gridAccepted (sampledProposal P n) (sampledLocation P n) n m β K z)
      ∂Q.prod (uniformGrid n)) = m * ∑ i : Fin n, R.real (Z ⁻¹' sampledSelection P m β K i) := by
  rw [integral_gridAccepted_eq_frequency (sampledProposal_measurable P)
    (sampledLocation_measurable P) n m β K]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change (Q.prod (uniformGrid n)).real (sampledSelection P m β K i) = _
  rw [measureReal_def, ← hZ.map_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable
    (sampledSelection_measurable P m β K i), measureReal_def]

/-- The active sampled center almost surely has strictly positive
proposal density. This removes zero-density endpoints of the inverse
when using the strict positive screening factors. -/
theorem sampledSelection_density_pos_ae {Q : Measure (FieldGrid n)} [IsProbabilityMeasure Q]
    (P : ProposalKernel) (m β K : ℝ) (i : Fin n) :
    ∀ᵐ z ∂Q.prod (uniformGrid n), z ∈ sampledSelection P m β K i →
      0 < P.density (z.1 i) (gridCenter P i z) := by
  have hD : Measurable (fun z : FieldGrid n × GridUniforms n =>
      P.density (z.1 i) (gridCenter P i z)) := by
    have hi : Measurable (fun w : FieldGrid n => w i) := (continuous_apply i).measurable
    exact P.continuous_density.measurable.comp
      ((hi.comp measurable_fst).prodMk (gridCenter_measurable P i))
  have hactive : ∀ᵐ z ∂Q.prod (uniformGrid n), z ∈ gridPresent P i →
      0 < P.density (z.1 i) (gridCenter P i z) := by
    have hset : MeasurableSet {z : FieldGrid n × GridUniforms n | z ∈ gridPresent P i →
        0 < P.density (z.1 i) (gridCenter P i z)} := by
      rw [show {z | z ∈ gridPresent P i → 0 < P.density (z.1 i) (gridCenter P i z)} =
        (gridPresent P i)ᶜ ∪ {z | 0 < P.density (z.1 i) (gridCenter P i z)} by
          ext z; simp [imp_iff_not_or]]
      exact (gridPresent_measurable P i).compl.union (measurableSet_lt measurable_const hD)
    rw [Measure.ae_prod_iff_ae_ae hset]
    refine ae_of_all _ fun w => ?_
    let B := {x : ℝ | P.density (w i) x ≤ 0}
    have hd : Measurable (P.density (w i)) :=
      (P.continuous_density.comp (continuous_const.prodMk continuous_id)).measurable
    have hB : MeasurableSet B := measurableSet_le hd measurable_const
    have hnull : spatialProposalMeasure P (w i) B = 0 := by
      rw [spatialProposalMeasure, withDensity_apply _ hB]
      refine lintegral_eq_zero_iff' ?_ |>.mpr ?_
      · exact hd.ennreal_ofReal.aemeasurable
      · exact (ae_restrict_mem hB).mono fun _ hx => ENNReal.ofReal_eq_zero.mpr hx
    let c := fun u : ℝ => generalizedInverse (proposalCDF P) (w i, u)
    have hc : Measurable c := (proposalCenter_measurable P).comp
      (measurable_const.prodMk measurable_id)
    have hZ : standardUniform.restrict (proposalUniforms P (w i)) (c ⁻¹' B) = 0 := by
      rw [← Measure.map_apply hc hB, proposalUniforms, map_proposalCenter]
      exact hnull
    have hae : ∀ᵐ u ∂standardUniform, u ∈ proposalUniforms P (w i) → u ∉ c ⁻¹' B := by
      apply (ae_restrict_iff' measurableSet_Ioc).mp
      exact measure_eq_zero_iff_ae_notMem.mp hZ
    rw [← uniform_coordinate n i] at hae
    have hmeas : MeasurableSet {u : ℝ | u ∈ proposalUniforms P (w i) → u ∉ c ⁻¹' B} := by
      rw [show {u | u ∈ proposalUniforms P (w i) → u ∉ c ⁻¹' B} =
        (proposalUniforms P (w i))ᶜ ∪ (c ⁻¹' B)ᶜ by ext u; simp [imp_iff_not_or]]
      exact measurableSet_Ioc.compl.union (hB.preimage hc).compl
    have hcoord := (ae_map_iff (measurable_pi_apply i).aemeasurable hmeas).mp hae
    exact hcoord.mono fun u hu hu' => lt_of_not_ge (hu hu')
  filter_upwards [hactive] with z hz hs
  apply hz
  have hp : i.val ∈ gridProposals (sampledProposal P n) n z :=
    mem_proposals_of_mem_accepted hs
  simpa [gridProposals, Finset.mem_range, sampledProposal, i.isLt] using hp

end SamplerLaw

/-- Positive proposal density implies all three archived screens,
including every prefix. The terminal upper bound is at the same
scale used by the local mass screen. -/
theorem screens_of_proposalDensity_pos (N : ℕ) {m b c₀ C₀ q ell : ℝ}
    (hm : 0 < m) (hc : 0 < c₀) (hC : 0 < C₀) {w : WeightedProfile} {x : ℝ}
    (h : 0 < proposalDensity N m b c₀ C₀ q ell w x) :
    c₀ * m < localMass m w x ∧ gaussianAverage b m w x < C₀ ∧
      ∀ k ≤ N, (∑ j ∈ range (k + 1), gaussianAverage b (dyadicRadius j) w x) <
        C₀ * ((k : ℝ) + 1) := by
  have hclip {r : ℝ} (hr : clip r ≠ 0) : 0 < r := by
    by_contra! hn
    exact hr (max_eq_left ((min_le_left r 1).trans hn))
  have hs : screenCutoff N m b c₀ C₀ w x ≠ 0 := by
    intro hzero
    simp [proposalDensity, screenedProposalDensity, hzero] at h
  simp only [screenCutoff, mul_ne_zero_iff] at hs
  have hM := hclip hs.1.1
  have hT := hclip hs.1.2
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 1 < localMass m w x / (c₀ * m) := by linarith only [hM]
    simpa only [one_mul] using (lt_div_iff₀ (mul_pos hc hm)).mp h1
  · have ht : 2 * gaussianAverage b m w x < 2 * C₀ :=
      (div_lt_iff₀ hC).mp (by linarith)
    linarith
  · intro k hk
    have hmem : k ∈ range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hne := (Finset.prod_ne_zero_iff.mp hs.2) k hmem
    have hp := hclip hne
    have hd : 0 < C₀ * ((k : ℝ) + 1) := by positivity
    have ht : 2 * (∑ j ∈ range (k + 1), gaussianAverage b (dyadicRadius j) w x) <
        2 * (C₀ * ((k : ℝ) + 1)) := (div_lt_iff₀ hd).mp (by linarith)
    linarith

/-- At the archived scale 2⁻ᴺ, the zero-based grid with 2^(N-2)
proposals has exactly the quarter-mass normalization. -/
theorem dyadic_grid_normalized (N : ℕ) (hN : 2 ≤ N) :
    ((2 ^ (N - 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-(N : ℝ)) = 1 / 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  simp only [Nat.add_sub_cancel_left, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_natCast, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num [Real.rpow_two]]
  field_simp

end SBM.SelectionProtocolGrid
