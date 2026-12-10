import SBM.SelectionSignOrthogonality
import Mathlib.Probability.UniformOn
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal

namespace SBM.SelectionSignLaw

open SBM.SelectionSignProjection SBM.SelectionSignOrthogonality

/-- The law of one vector of independent fair signs. -/
noncomputable def fairSigns (n : ℕ) : Measure (Signs n) := uniformOn univ

instance fairSigns_isProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (fairSigns n) :=
  uniformOn_isProbabilityMeasure (finite_univ) ⟨fun _ => false, trivial⟩

theorem fairSigns_eq_count (n : ℕ) :
    fairSigns n = ((2 : ℝ≥0∞) ^ n)⁻¹ • Measure.count := by
  ext A _
  rw [fairSigns, uniformOn_univ, Measure.smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

/-- The uniform cube law is the product of the fair one-sign laws. -/
theorem fairSigns_eq_pi (n : ℕ) :
    fairSigns n = Measure.pi (fun _ : Fin n => uniformOn (univ : Set Bool)) := by
  haveI : IsProbabilityMeasure (uniformOn (univ : Set Bool)) :=
    uniformOn_isProbabilityMeasure finite_univ ⟨false, trivial⟩
  apply Measure.ext_of_singleton
  intro s
  calc
    _ = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
      rw [fairSigns_eq_count, Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
    _ = _ := by
      rw [← univ_pi_singleton s, Measure.pi_pi]
      simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_bool, Nat.cast_ofNat,
        one_div, prod_const, card_univ, Fintype.card_fin, ENNReal.inv_pow]

/-- Independent fair coordinates give precisely the cube law. -/
theorem hasLaw_fairSigns_of_independent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {S : Fin n → Ω → Bool}
    (hS : ∀ i, HasLaw (S i) (uniformOn (univ : Set Bool)) P) (hInd : iIndepFun S P) :
    HasLaw (fun ω i => S i ω) (fairSigns n) P := by
  have hm := fun i => (hS i).aemeasurable
  refine ⟨aemeasurable_pi_lambda _ hm, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp hInd, fairSigns_eq_pi]
  congr 1
  funext i
  exact (hS i).map_eq

/-- The joint law needed for the two actual copies follows from
independent sign arrays and independence of their pair from the base
data, including the white noise and proposal uniforms. -/
theorem independent_signs_pair_hasLaw {Ω Base : Type*} [MeasurableSpace Ω] [MeasurableSpace Base]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Base} {n : ℕ}
    {Z : Ω → Base} {S T : Ω → Signs n} (hZ : HasLaw Z μ P)
    (hS : HasLaw S (fairSigns n) P) (hT : HasLaw T (fairSigns n) P)
    (hST : IndepFun S T P) (hInd : IndepFun Z (fun ω => (S ω, T ω)) P) :
    HasLaw (fun ω => (Z ω, S ω, T ω)) (μ.prod ((fairSigns n).prod (fairSigns n))) P := by
  have hpair := hS.aemeasurable.prodMk hT.aemeasurable
  refine ⟨hZ.aemeasurable.prodMk hpair, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hpair).mp hInd, hZ.map_eq,
    (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable hT.aemeasurable).mp hST,
    hS.map_eq, hT.map_eq]

theorem integral_fairSigns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} (f : Signs n → E) : (∫ s, f s ∂fairSigns n) = signMean f := by
  rw [fairSigns_eq_count, integral_smul_measure, integral_count, signMean, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- For a finite discrete second coordinate, sectionwise strong
measurability gives joint strong measurability. -/
theorem finite_right_stronglyMeasurable {Ω I E : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [Fintype I] [MeasurableSingletonClass I] [NormedAddCommGroup E]
    {f : Ω × I → E} (hf : ∀ i, StronglyMeasurable (fun ω => f (ω, i))) :
    StronglyMeasurable f := by
  classical
  have he : f = fun p => ∑ i, ({q : Ω × I | q.2 = i}).indicator (fun q => f (q.1, i)) p := by
    ext p
    rw [Finset.sum_eq_single p.2]
    · exact (indicator_of_mem (show p ∈ {q : Ω × I | q.2 = p.2} from rfl) _).symm
    · intro i _ hi
      rw [indicator_of_notMem (show p ∉ {q : Ω × I | q.2 = i} from
        fun h : p.2 = i => hi h.symm)]
    · exact fun h => (h (mem_univ _)).elim
  rw [he]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    ((hf i).comp_measurable measurable_fst).indicator (measurable_snd (measurableSet_singleton i))

theorem finite_right_integrable {Ω I E : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [Fintype I] [MeasurableSingletonClass I] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure I} [IsFiniteMeasure ν]
    {f : Ω × I → E} (hm : ∀ i, StronglyMeasurable (fun ω => f (ω, i)))
    (hf : ∀ i, Integrable (fun ω => f (ω, i)) μ) : Integrable f (μ.prod ν) :=
  (integrable_prod_iff' (finite_right_stronglyMeasurable hm).aestronglyMeasurable).2
    ⟨ae_of_all _ hf, Integrable.of_finite⟩

/-- The information contains all base data, with signs beyond the
revealed prefix erased. -/
def prefixInfo {Ω : Type*} [MeasurableSpace Ω] (n k : ℕ) :
    MeasurableSpace (Ω × Signs n) :=
  MeasurableSpace.comap (fun p : Ω × Signs n => (p.1, fillSuffix k p.2 (fun _ => false)))
    inferInstance

/-- The erased-prefix representation is exactly the sigma-algebra of
the base data joined with the first `k` revealed signs. -/
theorem prefixInfo_eq_join {Ω : Type*} [mΩ : MeasurableSpace Ω] (n k : ℕ) :
    prefixInfo (Ω := Ω) n k =
      (mΩ.comap (Prod.fst : Ω × Signs n → Ω)) ⊔
      ⨆ i : Fin n, if i.val < k then (inferInstance : MeasurableSpace Bool).comap
        (fun p : Ω × Signs n => p.2 i) else ⊥ := by
  let g := fun p : Ω × Signs n => (p.1, fillSuffix k p.2 (fun _ => false))
  change ((mΩ.comap Prod.fst) ⊔
    (inferInstance : MeasurableSpace (Signs n)).comap Prod.snd).comap g = _
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  change mΩ.comap Prod.fst ⊔ ((inferInstance : MeasurableSpace (Signs n)).comap
    (fun p : Ω × Signs n => fillSuffix k p.2 (fun _ => false))) = _
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  congr 1
  apply iSup_congr
  intro i
  rw [MeasurableSpace.comap_comp]
  by_cases hi : i.val < k <;> simp [Function.comp_def, fillSuffix, hi]

theorem prefixInfo_le {Ω : Type*} [MeasurableSpace Ω] (n k : ℕ) :
    prefixInfo (Ω := Ω) n k ≤ (inferInstance : MeasurableSpace (Ω × Signs n)) := by
  have hm : Measurable (fun s : Signs n => fillSuffix k s (fun _ => false)) := Measurable.of_discrete
  exact (measurable_fst.prodMk (hm.comp measurable_snd)).comap_le

set_option maxHeartbeats 800000 in
/-- Exact Bochner conditional expectation under the base law times
independent uniform signs. All base data, including the white noise
and proposal uniforms, belong to the conditioning sigma-field. -/
theorem conditional_signProjection {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} (k : ℕ) {V : Ω × Signs n → E}
    (hm : ∀ s, StronglyMeasurable (fun ω => V (ω, s)))
    (hi : ∀ s, Integrable (fun ω => V (ω, s)) μ) :
    (fun p : Ω × Signs n => signProjection n k (fun s => V (p.1, s)) p.2) =ᵐ[μ.prod (fairSigns n)]
      (μ.prod (fairSigns n))[V | prefixInfo (Ω := Ω) n k] := by
  let ν := fairSigns n
  let Q := fun p : Ω × Signs n => signProjection n k (fun s => V (p.1, s)) p.2
  let infoMap := fun p : Ω × Signs n => (p.1, fillSuffix k p.2 (fun _ => false))
  have hQm (s : Signs n) : StronglyMeasurable (fun ω => Q (ω, s)) := by
    simp only [Q, signProjection_eq_mean_fill, signMean]
    exact (Finset.stronglyMeasurable_fun_sum univ fun u _ => hm (fillSuffix k s u)).const_smul _
  have hQi (s : Signs n) : Integrable (fun ω => Q (ω, s)) μ := by
    simp only [Q, signProjection_eq_mean_fill, signMean]
    exact Integrable.fun_smul _ (integrable_finset_sum univ fun u _ => hi (fillSuffix k s u))
  have hQ : Integrable Q (μ.prod ν) := finite_right_integrable hQm hQi
  have hV : Integrable V (μ.prod ν) := finite_right_integrable hm hi
  have hinfo : prefixInfo (Ω := Ω) n k ≤ (inferInstance : MeasurableSpace (Ω × Signs n)) := prefixInfo_le n k
  have hsame : Q ∘ infoMap = Q := by
    funext p
    exact signProjection_eq_of_prefix _ (fun i hi' => by simp [infoMap, fillSuffix, hi'])
  have hcond : StronglyMeasurable[prefixInfo (Ω := Ω) n k] Q := by
    rw [← hsame]
    exact (finite_right_stronglyMeasurable hQm).comp_measurable (Measurable.of_comap_le le_rfl)
  refine ae_eq_condExp_of_forall_setIntegral_eq hinfo hV
    (fun _ _ _ => hQ.integrableOn) ?_ hcond.aestronglyMeasurable
  intro A hA _
  have hA' : ∃ B : Set (Ω × Signs n), MeasurableSet B ∧ infoMap ⁻¹' B = A := hA
  obtain ⟨B, hB, rfl⟩ := hA'
  have hAm : MeasurableSet (infoMap ⁻¹' B) := hinfo _ hA
  rw [← integral_indicator hAm, ← integral_indicator hAm,
    integral_prod _ (hQ.indicator hAm), integral_prod _ (hV.indicator hAm)]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  simp only [ν, integral_fairSigns]
  classical
  let T (s : Signs n) : E →ₗ[ℝ] E :=
    if infoMap (ω, s) ∈ B then LinearMap.id else 0
  have hT (s t : Signs n) (hst : ∀ i : Fin n, i.val < k → s i = t i) : T s = T t := by
    have hfill : fillSuffix k s (fun _ => false) = fillSuffix k t (fun _ => false) := by
      funext i
      by_cases hi' : i.val < k <;> simp [fillSuffix, hi', hst]
    simp [T, infoMap, hfill]
  have htest := signMean_test_projection (fun s => V (ω, s)) T hT
  have happly (s : Signs n) (v : E) :
      T s v = if infoMap (ω, s) ∈ B then v else 0 := by
    by_cases h : infoMap (ω, s) ∈ B <;> simp [T, h]
  simpa only [happly, Q, Set.indicator_apply, Set.mem_preimage] using htest

/-- The conditional increment under the product law equals half the
revealed sign times the averaged forced-sign difference. -/
theorem conditional_sign_increment {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} (i : Fin n) {V : Ω × Signs n → E}
    (hm : ∀ s, StronglyMeasurable (fun ω => V (ω, s)))
    (hi : ∀ s, Integrable (fun ω => V (ω, s)) μ) :
    ((μ.prod (fairSigns n))[V | prefixInfo (Ω := Ω) n (i.val + 1)] -
      (μ.prod (fairSigns n))[V | prefixInfo (Ω := Ω) n i.val]) =ᵐ[μ.prod (fairSigns n)]
      fun p => ((1 / 2 : ℝ) * signValue (p.2 i)) •
        branchDifference n i.val (fun s => V (p.1, s)) p.2 := by
  filter_upwards [conditional_signProjection (i.val + 1) hm hi,
    conditional_signProjection i.val hm hi] with p hnext hprev
  rw [Pi.sub_apply, ← hnext, ← hprev]
  exact signProjection_succ_sub i.isLt _ _

/-- Averaging a forced-sign difference in a test selected from the
prior information does not change the expected pairing. -/
theorem integrated_forced_difference_test {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} (i : Fin n) (V : Ω × Signs n → E) (T : Ω × Signs n → E →ₗ[ℝ] ℝ)
    (hT : ∀ ω s t, (∀ j : Fin n, j.val < i.val → s j = t j) → T (ω, s) = T (ω, t))
    (hraw : Integrable (fun p => T p
      (V (p.1, forceSign p.2 i true) - V (p.1, forceSign p.2 i false))) (μ.prod (fairSigns n)))
    (hproj : Integrable (fun p => T p (branchDifference n i.val (fun s => V (p.1, s)) p.2))
      (μ.prod (fairSigns n))) :
    (∫ p, T p (branchDifference n i.val (fun s => V (p.1, s)) p.2) ∂μ.prod (fairSigns n)) =
      ∫ p, T p (V (p.1, forceSign p.2 i true) - V (p.1, forceSign p.2 i false))
        ∂μ.prod (fairSigns n) := by
  rw [integral_prod _ hproj, integral_prod _ hraw]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  simp only [integral_fairSigns, ← projection_forceSign_difference i]
  exact signMean_test_projection (fun s => V (ω, forceSign s i true) -
    V (ω, forceSign s i false)) (fun s => T (ω, s)) (hT ω)

/-- The two copies have independent fair sign arrays conditional on
the shared base data. The orthogonality identity integrates exactly
over that base law. -/
theorem integrated_independent_sign_distance {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} {V : Ω × Signs n → E}
    (hm : ∀ s, StronglyMeasurable (fun ω => V (ω, s)))
    (h₂ : ∀ s, MemLp (fun ω => V (ω, s)) 2 μ) :
    (∫ p, ‖V (p.1, p.2.1) - V (p.1, p.2.2)‖ ^ 2 ∂μ.prod ((fairSigns n).prod (fairSigns n))) =
      ∫ ω, (1 / 2 : ℝ) *
        ∑ i : Fin n, signMean (fun s => ‖branchDifference n i.val (fun t => V (ω, t)) s‖ ^ 2) ∂μ := by
  have hF : Integrable (fun p : Ω × (Signs n × Signs n) =>
      ‖V (p.1, p.2.1) - V (p.1, p.2.2)‖ ^ 2) (μ.prod ((fairSigns n).prod (fairSigns n))) :=
    finite_right_integrable (fun p => ((hm p.1).sub (hm p.2)).norm.pow 2)
      (fun p => (h₂ p.1 |>.sub (h₂ p.2)).integrable_norm_pow' (p := 2))
  rw [integral_prod _ hF]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  change (∫ y : Signs n × Signs n, ‖V (ω, y.1) - V (ω, y.2)‖ ^ 2
    ∂(fairSigns n).prod (fairSigns n)) = _
  rw [integral_prod_symm _ Integrable.of_finite]
  simp only [integral_fairSigns]
  exact independent_sign_distance_eq_sum (fun s => V (ω, s))

/-- The sum of the separate sign energies in the order used by the
finite-grid separation estimate. -/
theorem integrated_independent_sign_distance_eq_sum {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} {V : Ω × Signs n → E}
    (hm : ∀ s, StronglyMeasurable (fun ω => V (ω, s)))
    (h₂ : ∀ s, MemLp (fun ω => V (ω, s)) 2 μ) :
    (∫ p, ‖V (p.1, p.2.1) - V (p.1, p.2.2)‖ ^ 2 ∂μ.prod ((fairSigns n).prod (fairSigns n))) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∫ p, ‖branchDifference n i.val (fun t => V (p.1, t)) p.2‖ ^ 2
        ∂μ.prod (fairSigns n) := by
  have hLp (i : Fin n) (s : Signs n) :
      MemLp (fun ω => branchDifference n i.val (fun t => V (ω, t)) s) 2 μ := by
    simp only [← projection_forceSign_difference i, signProjection_eq_mean_fill, signMean]
    exact (memLp_finset_sum univ (fun u _ =>
      (h₂ (forceSign (fillSuffix i.val s u) i true)).sub
      (h₂ (forceSign (fillSuffix i.val s u) i false)))).const_smul _
  have hsm (i : Fin n) (s : Signs n) :
      StronglyMeasurable (fun ω => branchDifference n i.val (fun t => V (ω, t)) s) := by
    simp only [← projection_forceSign_difference i, signProjection_eq_mean_fill, signMean]
    exact (Finset.stronglyMeasurable_fun_sum univ (fun u _ =>
      (hm (forceSign (fillSuffix i.val s u) i true)).sub
      (hm (forceSign (fillSuffix i.val s u) i false)))).const_smul _
  have hI (i : Fin n) :
      Integrable (fun p => ‖branchDifference n i.val (fun t => V (p.1, t)) p.2‖ ^ 2)
        (μ.prod (fairSigns n)) :=
    finite_right_integrable (fun s => (hsm i s).norm.pow 2)
      (fun s => (hLp i s).integrable_norm_pow' (p := 2))
  rw [integrated_independent_sign_distance hm h₂, integral_const_mul,
    integral_finset_sum _ (fun i _ => by
      simpa only [integral_fairSigns] using (hI i).integral_prod_left)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [integral_prod _ (hI i)]
  simp only [integral_fairSigns]

/-- Transfer the finite-sign distance identity to a coupled pair
specified by its joint base-and-sign law. The stochastic construction
enters only through this law and the measurable outcome map. -/
theorem distance_of_base_and_signs_law {Ω Base E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Base] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} {μ : Measure Base} [IsFiniteMeasure μ] {n : ℕ}
    {Z : Ω → Base} {S T : Ω → Signs n}
    (hlaw : HasLaw (fun ω => (Z ω, S ω, T ω)) (μ.prod ((fairSigns n).prod (fairSigns n))) P)
    {V : Base × Signs n → E}
    (hm : ∀ s, StronglyMeasurable (fun ω => V (ω, s)))
    (h₂ : ∀ s, MemLp (fun ω => V (ω, s)) 2 μ) :
    (∫ ω, ‖V (Z ω, S ω) - V (Z ω, T ω)‖ ^ 2 ∂P) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∫ p, ‖branchDifference n i.val (fun t => V (p.1, t)) p.2‖ ^ 2
        ∂μ.prod (fairSigns n) := by
  let f := fun p : Base × (Signs n × Signs n) => ‖V (p.1, p.2.1) - V (p.1, p.2.2)‖ ^ 2
  have hf : StronglyMeasurable f :=
    finite_right_stronglyMeasurable fun st => ((hm st.1).sub (hm st.2)).norm.pow 2
  have h := hlaw.integral_comp hf.aestronglyMeasurable
  exact h.trans (integrated_independent_sign_distance_eq_sum hm h₂)

end SBM.SelectionSignLaw
