import SBM.SelectionTentGridFrequency
import SBM.SelectionProposalPhysicalTwoTime

open MeasureTheory Set Finset
open scoped BigOperators

namespace SBM.SelectionSampler

open SBM.SelectionLimit SBM.SelectionPacking
open SBM.SelectionProposalPhysicalMoments SBM.SelectionTwoTimeLaplace

variable [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
variable {n : ℕ} [MeasurableSpace (FieldGrid n)] [OpensMeasurableSpace (FieldGrid n)]

local notation "window" => Icc (-1 : ℝ) 1
local notation "windowVolume" => (Measure.restrict (volume : Measure ℝ) window)

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
  [OpensMeasurableSpace (FieldGrid n)] in
private theorem seed_integral_of_conditional {Q : Measure (FieldGrid n)} [IsProbabilityMeasure Q]
    {f : FieldGrid n × GridUniforms n → ℝ} {g : FieldGrid n → ℝ}
    (h : (Q.prod (uniformGrid n))[f | fieldSigma (FieldGrid n) (GridUniforms n)] =ᵐ[Q.prod (uniformGrid n)]
      fun z => g z.1) :
    (∫ z, f z ∂Q.prod (uniformGrid n)) = ∫ w, g w ∂Q := by
  have hm : fieldSigma (FieldGrid n) (GridUniforms n) ≤ (inferInstance : MeasurableSpace _) :=
    measurable_fst.comap_le
  letI : IsFiniteMeasure ((Q.prod (uniformGrid n)).trim hm) := isFiniteMeasure_trim hm
  letI : SigmaFinite Q := IsFiniteMeasure.toSigmaFinite _
  letI : SigmaFinite ((Q.prod (uniformGrid n)).trim hm) := IsFiniteMeasure.toSigmaFinite _
  calc
    _ = ∫ z, (Q.prod (uniformGrid n))[f | fieldSigma (FieldGrid n) (GridUniforms n)] z
        ∂Q.prod (uniformGrid n) := (@integral_condExp _ ℝ _ _ (Q.prod (uniformGrid n)) f _ _ _ hm _).symm
    _ = ∫ z, g z.1 ∂Q.prod (uniformGrid n) := integral_congr_ae h
    _ = _ := by rw [integral_prod (μ := Q) (ν := uniformGrid n) _ (integrable_condExp.congr h)]; simp

/-- The mass of a successful draw equals the one-proposal test integrated
against the corresponding marginal of the field law. -/
theorem sampled_occurrence_probability (P : ProposalKernel) (Q : Measure (FieldGrid n))
    [IsProbabilityMeasure Q] (i : Fin n) :
    (Q.prod (uniformGrid n)).real (sampledProposal P n i) =
      ∫ w, P.oneProposal w ∂Q.map (fun v => v i) := by
  have he := seed_integral_of_conditional (Q := Q) (n := n)
    (f := (gridPresent P i).indicator (fun _ => (1 : ℝ))) (g := fun w => P.oneProposal (w i))
    (conditional_one_proposal P Q i)
  rw [integral_indicator (gridPresent_measurable P i), setIntegral_const, smul_eq_mul, mul_one] at he
  have hi : Measurable (fun v : FieldGrid n => v i) := (continuous_apply i).measurable
  rw [integral_map hi.aemeasurable P.oneProposal.continuous.measurable.aestronglyMeasurable,
    sampledProposal, dif_pos i.isLt]
  exact he

/-- The unconditional pair density of the actual normalized proposal
kernel, in the order later center, earlier center. -/
noncomputable def sampledPairDensity (P : ProposalKernel) (Q : Measure (FieldGrid n))
    (i j : Fin n) (v w : ℝ) : ℝ :=
  ∫ f, P.density (f i) v * P.density (f j) w ∂Q

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
private theorem pair_density_integrable (P : ProposalKernel) (Q : Measure (FieldGrid n))
    [IsFiniteMeasure Q] (i j : Fin n) {W : ℝ × ℝ → ℝ}
    (hW : Measurable W) (hB : ∀ z, ‖W z‖ ≤ 1) :
    Integrable (fun z : FieldGrid n × (ℝ × ℝ) =>
      W z.2 * (P.density (z.1 i) z.2.1 * P.density (z.1 j) z.2.2))
      (Q.prod ((Measure.prod windowVolume windowVolume))) := by
  refine (integrable_const (P.cap * P.cap)).mono' ?_ (ae_of_all _ fun z => ?_)
  · have hm (k : Fin n) {g : FieldGrid n × (ℝ × ℝ) → ℝ} (hg : Continuous g) :
        Measurable (fun z => P.density (z.1 k) (g z)) :=
      (P.continuous_density.comp (((continuous_apply k).comp continuous_fst).prodMk hg)).measurable
    exact ((hW.comp measurable_snd).mul
      ((hm i (continuous_fst.comp continuous_snd)).mul (hm j (continuous_snd.comp continuous_snd)))).aestronglyMeasurable
  · have h₀ := mul_nonneg (P.nonneg (z.1 i) z.2.1) (P.nonneg (z.1 j) z.2.2)
    rw [norm_mul, Real.norm_of_nonneg h₀]
    exact (mul_le_mul_of_nonneg_right (hB z.2) h₀).trans (by
      rw [one_mul]
      exact mul_le_mul (P.density_le _ _) (P.density_le _ _) (P.nonneg _ _) P.cap_nonneg)

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
private theorem window_strip_integral (g : ℝ × ℝ → ℝ) (r : ℝ) (hg : Integrable
    (fun z => {z : ℝ × ℝ | |z.1-z.2| ≤ r}.indicator (fun _ => (1 : ℝ)) z * g z)
      ((Measure.prod windowVolume windowVolume))) :
    (∫ z, {z : ℝ × ℝ | |z.1-z.2| ≤ r}.indicator (fun _ => (1 : ℝ)) z * g z
        ∂(Measure.prod windowVolume windowVolume)) =
      ∫ v in window, ∫ w in window ∩ Icc (v-r) (v+r), g (v,w) := by
  rw [integral_prod _ hg]
  refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
  have hI (w : ℝ) : |v-w| ≤ r ↔ w ∈ Icc (v-r) (v+r) := by
    rw [abs_le]
    constructor
    · intro h
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · intro h
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have he (w : ℝ) : {z : ℝ × ℝ | |z.1-z.2| ≤ r}.indicator (fun _ => (1 : ℝ)) (v,w) * g (v,w) =
      (Icc (v-r) (v+r)).indicator (fun w => g (v,w)) w := by
    classical
    simp only [indicator_apply, mem_setOf_eq, hI]
    split <;> simp
  simp only [he, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  rw [inter_comm]

/-- Exact close-pair law for the actual normalized sampler. The time
condition removes the temporal part of the parabolic max, leaving the
integral of the true pair density over the spatial strip. -/
theorem sampled_close_pair_probability (P : ProposalKernel) (Q : Measure (FieldGrid n))
    [IsProbabilityMeasure Q] {i j : Fin n} (hij : j < i)
    {m r : ℝ} (hm : 0 ≤ m) (hlag : Real.sqrt (gridLag m (i.val-j.val)) ≤ r) :
    (Q.prod (uniformGrid n)).real
        (closePairEvent (sampledProposal P n) (sampledLocation P n) m r i j) =
      ∫ v in window, ∫ w in window ∩ Icc (v-r) (v+r), sampledPairDensity P Q i j v w := by
  letI : SigmaFinite Q := IsFiniteMeasure.toSigmaFinite _
  let T : Set (ℝ × ℝ) := {z | |z.1-z.2| ≤ r}
  let W := T.indicator (fun _ => (1 : ℝ))
  have hT : MeasurableSet T := measurableSet_le
    (measurable_fst.sub measurable_snd).abs measurable_const
  have hW : Measurable W := measurable_const.indicator hT
  have hB (z : ℝ × ℝ) : ‖W z‖ ≤ 1 := by
    classical
    simp only [W, indicator_apply]
    split <;> norm_num
  let S := closePairEvent (sampledProposal P n) (sampledLocation P n) m r i j
  have hS : MeasurableSet S := closePairEvent_measurable (sampledProposal_measurable P)
    (sampledLocation_measurable P) m r i j
  have he (z : FieldGrid n × GridUniforms n) : S.indicator (fun _ => (1 : ℝ)) z =
      (gridPresent P i ∩ gridPresent P j).indicator
        (fun z => W (gridCenter P i z, gridCenter P j z)) z := by
    classical
    have hDist := gridDistance_of_earlier hm (fun k => sampledLocation P n k z)
      (show j.val ≤ i.val from hij.le)
    simp only [sampledLocation, dif_pos i.isLt, dif_pos j.isLt] at hDist
    simp only [S, closePairEvent, indicator_apply, mem_inter_iff, mem_setOf_eq,
      sampledProposal, sampledLocation, dif_pos i.isLt, dif_pos j.isLt, hDist, max_le_iff, hlag,
      true_and, W, T]
    by_cases h : z ∈ gridPresent P i ∧ z ∈ gridPresent P j
    · simp [h]
    · simp [h]
  have hc := seed_integral_of_conditional (Q := Q) (n := n)
    (f := (gridPresent P i ∩ gridPresent P j).indicator
      (fun z => W (gridCenter P i z, gridCenter P j z)))
    (g := fun w => P.twoProposal W 1 hW hB (w i,w j))
    (conditional_two_proposals P Q hij.ne' W 1 hW hB)
  have hi := pair_density_integrable P Q i j hW hB
  have hF : Integrable (fun z : ℝ × ℝ => W z * sampledPairDensity P Q i j z.1 z.2)
      ((Measure.prod windowVolume windowVolume)) := by
    simpa only [sampledPairDensity, integral_const_mul] using hi.integral_prod_right
  calc
    _ = ∫ z, S.indicator (fun _ => (1 : ℝ)) z ∂Q.prod (uniformGrid n) := by
      rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ f, P.twoProposal W 1 hW hB (f i, f j) ∂Q := by simp_rw [he]; exact hc
    _ = ∫ z, W z * sampledPairDensity P Q i j z.1 z.2 ∂(Measure.prod windowVolume windowVolume) := by
      simp_rw [ProposalKernel.twoProposal_apply]
      rw [integral_integral_swap hi]
      simp only [sampledPairDensity, integral_const_mul]
    _ = _ := window_strip_integral _ r hF


omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
private theorem bounded_mass_probability {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {g : Ω → ℝ}
    (hg : Measurable g) (h₀ : ∀ w, 0 ≤ g w) (h₁ : ∀ w, g w ≤ 1/4)
    {p : ℝ} (hp : 0 < p) (hmean : p/8 ≤ ∫ w, g w ∂Q) :
    p/4 ≤ Q.real {w | p/16 ≤ g w} := by
  let A := {w | p/16 ≤ g w}
  have hA : MeasurableSet A := measurableSet_le measurable_const hg
  have hgI : Integrable g Q :=
    (integrable_const (1/4 : ℝ)).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (h₀ w)]; exact h₁ w)
  have hc : Integrable (fun w => p/16 + A.indicator (fun _ => (1/4 : ℝ)) w) Q :=
    (integrable_const _).add ((integrable_const _).indicator hA)
  have hbound := integral_mono hgI hc (fun w => by
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      exact (h₁ w).trans (le_add_of_nonneg_left (by positivity))
    · rw [indicator_of_notMem hw, add_zero]
      exact (lt_of_not_ge hw).le)
  change p/4 ≤ Q.real A
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),
    integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul,
    integral_indicator hA, setIntegral_const, smul_eq_mul] at hbound
  linarith

/-- The dyadic close-pair estimate and finite charging give both an
expected retained-mass margin and a positive-probability retained mass
on the actual uniform sampler. The threshold is uniform in grid depth. -/
theorem sampled_retention_from_density (P : ProposalKernel) (Q : Measure (FieldGrid n))
    [IsProbabilityMeasure Q] {m ell β p C : ℝ} (hm : 0 < m)
    (hnorm : (n : ℝ)*m = 1/4) (hell : ell ∈ Ioo (1/2 : ℝ) 1)
    (hβ : 0 ≤ β) (hβα : β < 4-2*ell) (hp : 0 < p) (hC : 0 ≤ C)
    (hMarginal : ∀ i : Fin n, p ≤ ∫ w, P.oneProposal w ∂Q.map (fun z => z i))
    (hPair : ∀ i j : Fin n, j < i → ∀ v ∈ window, ∀ w ∈ window,
      sampledPairDensity P Q i j v w ≤ C * gridLag m (i.val-j.val)^(-ell) *
        (Real.sqrt m + |v-w| + Real.sqrt (gridLag m (i.val-j.val)))) :
    let E := 1/32 + ((12*C)/(16*(1-ell))) * (2 : ℝ)^β /
      (1-(2 : ℝ)^(β-(4-2*ell)))
    let K := 1+8*E/p
    let g := fun z => gridMass m (gridAccepted (sampledProposal P n) (sampledLocation P n) n m β K z)
    0 < K ∧
      p/8 ≤ (∫ z, g z ∂Q.prod (uniformGrid n)) ∧
      p/4 ≤ (Q.prod (uniformGrid n)).real {z | p/16 ≤ g z} := by
  let E := 1/32 + ((12*C)/(16*(1-ell))) * (2 : ℝ)^β /
    (1-(2 : ℝ)^(β-(4-2*ell)))
  let K := 1+8*E/p
  let A := sampledProposal P n
  let x := sampledLocation P n
  let g := fun z => gridMass m (gridAccepted A x n m β K z)
  have htimeExp : (2 : ℝ)^(β-(4-2*ell)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hβα)
  have hEll : 0 ≤ ell := by linarith [hell.1]
  have hE : 0 ≤ E := by
    have h₁ : 0 < 1-ell := sub_pos.mpr hell.2
    have h₂ : 0 < 1-(2 : ℝ)^(β-(4-2*ell)) := sub_pos.mpr htimeExp
    dsimp [E]
    positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hthr : E/K ≤ p/8 := by
    rw [div_le_iff₀ hK]
    have he : (p/8)*K = p/8 + E := by dsimp [K]; field_simp
    rw [he]
    linarith
  let f (i j : ℕ) (v w : ℝ) := if hi : i < n then
    if hj : j < n then sampledPairDensity P Q ⟨i,hi⟩ ⟨j,hj⟩ v w else 0 else 0
  have hfn (i j : ℕ) (v w : ℝ) : 0 ≤ f i j v w := by
    by_cases hi : i < n
    · by_cases hj : j < n
      · simp only [f, dif_pos hi, dif_pos hj, sampledPairDensity]
        exact integral_nonneg fun z => mul_nonneg (P.nonneg _ _) (P.nonneg _ _)
      · simp [f, hi, hj]
    · simp [f, hi]
  have hmean : p/8 ≤ ∫ z, g z ∂Q.prod (uniformGrid n) := by
    refine integral_gridAccepted_ge_of_density
      (sampledProposal_measurable P) (sampledLocation_measurable P)
      n hm hβ hβα hK hC hEll hell.2 hnorm ?_ f hfn ?_ ?_ hthr
    · intro j hj
      exact (sampled_occurrence_probability P Q ⟨j,hj⟩).symm ▸ hMarginal ⟨j,hj⟩
    · intro i hi j hj v hv w hw
      simpa only [f, dif_pos hi, dif_pos (hj.trans hi)] using
        hPair ⟨i,hi⟩ ⟨j,hj.trans hi⟩ hj v hv w hw
    · intro r _ _ i hi j hj hlag
      simpa only [f, dif_pos hi, dif_pos (hj.trans hi)] using
        (sampled_close_pair_probability P Q (i := ⟨i,hi⟩) (j := ⟨j,hj.trans hi⟩)
          hj hm.le hlag).le
  have hs (z : FieldGrid n × GridUniforms n) : gridAccepted A x n m β K z ⊆ range n :=
    fun i hi => mem_range.mpr (lt_of_mem_accepted hi)
  have hg : Measurable g := by
    classical
    have he (z : FieldGrid n × GridUniforms n) : (range n).filter (fun i => i ∈ gridAccepted A x n m β K z) =
        gridAccepted A x n m β K z := by
      ext i
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hs z h,h⟩⟩
    have hg' : g = fun z => ∑ i ∈ range n,
        {u | i ∈ gridAccepted A x n m β K u}.indicator (fun _ => m) z := by
      funext z
      simp only [← sum_filter, indicator_apply, mem_setOf_eq, he, sum_const, nsmul_eq_mul, g, gridMass]
    rw [hg']
    exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator
      (gridAccepted_measurable (sampledProposal_measurable P) (sampledLocation_measurable P) n m β K i)
  have hg₀ (z : FieldGrid n × GridUniforms n) : 0 ≤ g z := by dsimp [g,gridMass]; positivity
  have hg₁ (z : FieldGrid n × GridUniforms n) : g z ≤ 1/4 := by
    have h := Nat.cast_le (α := ℝ).2 (card_le_card (hs z))
    exact (mul_le_mul_of_nonneg_right h hm.le).trans_eq (by simpa using hnorm)
  exact ⟨hK, hmean, bounded_mass_probability hg hg₀ hg₁ hp hmean⟩

end SBM.SelectionSampler
