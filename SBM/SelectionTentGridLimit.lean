import SBM.SelectionTentGridRetainedLaw
import SBM.SelectionLimitPath

open MeasureTheory Set Filter Finset
open scoped BigOperators ENNReal Topology

namespace SBM.SelectionSampler

open SBM SBM.SelectionLimit SBM.SelectionPacking
open SBM.SelectionProposalPhysicalMoments SBM.SelectionTwoTimeLaplace SBM.SelectionFinitePointMild

variable [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

variable {N : ℕ} [m₀ : MeasurableSpace (FieldGrid (tentGridSize N))]
variable [BorelSpace (FieldGrid (tentGridSize N))]

local notation "window" => Icc (-1 : ℝ) 1

private theorem field_eval_measurable (x : ℝ) : Measurable (fun w : WeightedProfile => fieldValue w x) :=
  (continuous_fieldValue.comp (continuous_id.prodMk continuous_const)).measurable

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
private theorem grid_mass_pos (N : ℕ) : 0 < dyadicRadius N :=
  Real.rpow_pos_of_pos (by norm_num) _

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
private theorem grid_strength_pos (N : ℕ) : 0 < tentGridStrength N :=
  inv_pos.mpr (Real.sqrt_pos.mpr (grid_mass_pos N))

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] m₀
  [BorelSpace (FieldGrid (tentGridSize N))] in
private theorem grid_time_bounds (hN : 2 ≤ N) (i : Fin (tentGridSize N)) :
    1 ≤ tentGridTime N i ∧ tentGridTime N i ≤ 2 := by
  have hnorm := dyadic_grid_normalization N hN
  have hidx : (i.val : ℝ) ≤ (tentGridSize N : ℝ) := by exact_mod_cast i.isLt.le
  have hmul := mul_le_mul_of_nonneg_right hidx (grid_mass_pos N).le
  have hn : (tentGridSize N : ℝ) * dyadicRadius N = 1/4 := hnorm
  change 1 ≤ 1+4*(i.val : ℝ)*dyadicRadius N ∧ 1+4*(i.val : ℝ)*dyadicRadius N ≤ 2
  exact ⟨le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg i.val)) (grid_mass_pos N).le), by nlinarith only [hmul, hn]⟩

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] m₀
  [BorelSpace (FieldGrid (tentGridSize N))] in
private theorem grid_initial_slab (hN : 3 ≤ N) (i : Fin (tentGridSize N)) :
    8*dyadicRadius N ≤ tentGridTime N i := by
  have hsmall : dyadicRadius N ≤ (1/8 : ℝ) := by
    unfold dyadicRadius
    calc
      _ ≤ (2 : ℝ)^(-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hN))
      _ = _ := by norm_num
  linarith [hsmall, (grid_time_bounds (by omega : 2 ≤ N) i).1]


set_option maxHeartbeats 850000 in
private theorem tent_grid_limiting_marginals (W : PhysicalBridgeDrivingLaw ν)
    (Q : Measure (FieldGrid (tentGridSize N))) [IsProbabilityMeasure Q] (hN : 3 ≤ N)
    (hLaw : TentGridFieldLaw Q)
    {ell C b tilt E D : ℝ} (hell : ell ∈ Ioo (1/2 : ℝ) 1) (hC : 0 < C)
    (hEnv : PhysicalSingleProposalEnvelope ell C) (hLow : PhysicalProposalCompactLower ell)
    (hb : 0 < b) (hTilt : 0 < tilt) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hScreen : TentGridScreenLaw Q ell b tilt E D) :
    ∃ c₀ C₀ p : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < p ∧
      let P := screenedKernel N (grid_mass_pos N) hb (grid_strength_pos N) c₀ C₀ ell
      ∀ i : Fin (tentGridSize N), p ≤ ∫ w, P.oneProposal w ∂Q.map (fun z => z i) := by
  let n := tentGridSize N
  let m := dyadicRadius N
  let q := tentGridStrength N
  let ρ (i : Fin n) := Q.map (fun w => w i)
  have hEval (i : Fin n) : Measurable (fun w : FieldGrid n => w i) := (continuous_apply i).measurable
  letI (i : Fin n) : IsFiniteMeasure (ρ i) := by dsimp [ρ]; infer_instance
  have hXi (i : Fin n) (x : ℝ) (hx : x ∈ window) :
      Integrable (fun w => fieldValue w x) (ρ i) :=
    (integrable_map_measure (field_eval_measurable x).aestronglyMeasurable (hEval i).aemeasurable).2
      (hLaw.firstMoment i x hx)
  have hXY (i : Fin n) (x : ℝ) (hx : x ∈ window) (y : ℝ) :
      Integrable (fun w => fieldValue w x * fieldValue w y) (ρ i) :=
    (integrable_map_measure ((field_eval_measurable x).mul (field_eval_measurable y)).aestronglyMeasurable
      (hEval i).aemeasurable).2 (hLaw.productMoment i x hx y)
  have hLap (i : Fin n) (x : ℝ) (hx : x ∈ window) (y a b : ℝ) (ha : q ≤ a) (hb : 0 ≤ b)
      {V : ℝ × ℝ → ℝ}
      (hV : IsFinitePointLimit
        (Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false a) true b)
        (fun k => if k then y else x) V) :
      (∫ w, Real.exp (-(a*fieldValue w x+b*fieldValue w y)) ∂ρ i) =
        Real.exp (-(∫ z, tent z * V (tentGridTime N i,z))) := by
    simp only [ρ]
    rw [integral_map (hEval i).aemeasurable
      ((((field_eval_measurable x).const_mul a).add
          ((field_eval_measurable y).const_mul b)).neg.exp).aestronglyMeasurable]
    exact hLaw.twoAtomLaplace i x hx y a b ha hb hV
  have hSingle (i : Fin n) (x : ℝ) (hx : x ∈ window) :
      (∫⁻ w, ENNReal.ofReal (baseDensity q ell w x *
        Real.exp (tilt * gaussianAverage b m w x)) ∂ρ i) ≤ ENNReal.ofReal E := by
    have hB : Measurable (fun w : WeightedProfile => baseDensity q ell w x) :=
      ((continuous_baseDensity q ell).comp (continuous_id.prodMk continuous_const)).measurable
    have hG : Measurable (fun w : WeightedProfile => gaussianAverage b m w x) :=
      ((continuous_gaussianAverage hb (grid_mass_pos N)).comp
        (continuous_id.prodMk continuous_const)).measurable
    simp only [ρ]
    rw [lintegral_map (hB.mul (hG.const_mul tilt).exp).ennreal_ofReal (hEval i)]
    exact hScreen.single i x hx
  have hPrefix (i : Fin n) (k : ℕ) (hk : k ≤ N) (x : ℝ) (hx : x ∈ window) :
      (∫⁻ w, ENNReal.ofReal (baseDensity q ell w x *
        Real.exp (tilt * ∑ j ∈ Finset.range (k+1), gaussianAverage b (dyadicRadius j) w x)) ∂ρ i) ≤
        ENNReal.ofReal (E*Real.exp (D*(k+1))) := by
    have hB : Measurable (fun w : WeightedProfile => baseDensity q ell w x) :=
      ((continuous_baseDensity q ell).comp (continuous_id.prodMk continuous_const)).measurable
    have hG : Measurable (fun w : WeightedProfile =>
        ∑ j ∈ Finset.range (k+1), gaussianAverage b (dyadicRadius j) w x) :=
      Finset.measurable_fun_sum _ fun j _ => ((continuous_gaussianAverage hb (grid_mass_pos j)).comp
        (continuous_id.prodMk (continuous_const (y := x)))).measurable
    simp only [ρ]
    rw [lintegral_map (hB.mul (hG.const_mul tilt).exp).ennreal_ofReal (hEval i)]
    exact hScreen.prefixMoment i k hk x hx
  have hN' : 2 ≤ N := by omega
  obtain ⟨c₀,C₀,p,hc₀,hC₀,hp,hProb⟩ :=
    uniform_tent_grid_proposal_frequency (I := Fin n) W ρ (fun _ => N) (fun _ => m)
      (tentGridTime N) (fun _ => grid_mass_pos N) (fun i => (grid_time_bounds hN' i).1)
      (fun i => (grid_time_bounds hN' i).2) (grid_initial_slab hN)
      hell hC hEnv hLow hb hTilt hE hD hXi hXY hLap hSingle hPrefix
  exact ⟨c₀,C₀,p,hc₀,hC₀,hp,hProb⟩

set_option maxHeartbeats 1200000 in
/-- Uniform one-point proposal bounds on a family of exact grid laws.
The cutoffs and probability margin are shared across all dyadic depths. -/
theorem tent_grid_limiting_marginals_uniform
    [∀ n : ℕ, MeasurableSpace (FieldGrid (tentGridSize n))]
    [∀ n : ℕ, BorelSpace (FieldGrid (tentGridSize n))]
    (W : PhysicalBridgeDrivingLaw ν)
    (Q : ∀ n : ℕ, Measure (FieldGrid (tentGridSize n))) [∀ n, IsProbabilityMeasure (Q n)]
    (hLaw : ∀ n ≥ 3, TentGridFieldLaw (Q n))
    {ell C b tilt E D : ℝ} (hell : ell ∈ Ioo (1/2 : ℝ) 1) (hC : 0 < C)
    (hEnv : PhysicalSingleProposalEnvelope ell C) (hLow : PhysicalProposalCompactLower ell)
    (hb : 0 < b) (hTilt : 0 < tilt) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hScreen : ∀ n ≥ 3, TentGridScreenLaw (Q n) ell b tilt E D) :
    ∃ c₀ C₀ p : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < p ∧
      ∀ n ≥ 3, ∀ i : Fin (tentGridSize n),
        p ≤ ∫ w, (screenedKernel n (grid_mass_pos n) hb (grid_strength_pos n)
          c₀ C₀ ell).oneProposal w ∂(Q n).map (fun z => z i) := by
  let I := Σ n : {n : ℕ // 3 ≤ n}, Fin (tentGridSize n)
  let n (i : I) : ℕ := i.1
  let m (i : I) := dyadicRadius (n i)
  let t (i : I) := tentGridTime (n i) i.2
  let ρ (i : I) := (Q (n i)).map (fun w => w i.2)
  have hEval (i : I) : Measurable (fun w : FieldGrid (tentGridSize (n i)) => w i.2) :=
    (continuous_apply i.2).measurable
  letI (i : I) : IsFiniteMeasure (ρ i) := by dsimp [ρ]; infer_instance
  have h2 (i : I) : 2 ≤ n i := (by decide : 2 ≤ 3).trans i.1.property
  have hXi (i : I) (x : ℝ) (hx : x ∈ window) :
      Integrable (fun w => fieldValue w x) (ρ i) :=
    (integrable_map_measure (field_eval_measurable x).aestronglyMeasurable (hEval i).aemeasurable).2
      ((hLaw (n i) i.1.property).firstMoment i.2 x hx)
  have hXY (i : I) (x : ℝ) (hx : x ∈ window) (y : ℝ) :
      Integrable (fun w => fieldValue w x * fieldValue w y) (ρ i) :=
    (integrable_map_measure ((field_eval_measurable x).mul (field_eval_measurable y)).aestronglyMeasurable
      (hEval i).aemeasurable).2 ((hLaw (n i) i.1.property).productMoment i.2 x hx y)
  have hLap (i : I) (x : ℝ) (hx : x ∈ window) (y a b' : ℝ)
      (ha : tentGridStrength (n i) ≤ a) (hb' : 0 ≤ b') {V : ℝ × ℝ → ℝ}
      (hV : IsFinitePointLimit
        (Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false a) true b')
        (fun k => if k then y else x) V) :
      (∫ w, Real.exp (-(a * fieldValue w x + b' * fieldValue w y)) ∂ρ i) =
        Real.exp (-(∫ z, tent z * V (t i, z))) := by
    simp only [ρ]
    rw [integral_map (hEval i).aemeasurable
      ((((field_eval_measurable x).const_mul a).add
        ((field_eval_measurable y).const_mul b')).neg.exp).aestronglyMeasurable]
    exact (hLaw (n i) i.1.property).twoAtomLaplace i.2 x hx y a b' ha hb' hV
  have hSingle (i : I) (x : ℝ) (hx : x ∈ window) :
      (∫⁻ w, ENNReal.ofReal (baseDensity (tentGridStrength (n i)) ell w x *
        Real.exp (tilt * gaussianAverage b (m i) w x)) ∂ρ i) ≤ ENNReal.ofReal E := by
    have hB : Measurable (fun w : WeightedProfile => baseDensity (tentGridStrength (n i)) ell w x) :=
      ((continuous_baseDensity _ ell).comp (continuous_id.prodMk (continuous_const (y := x)))).measurable
    have hG : Measurable (fun w : WeightedProfile => gaussianAverage b (m i) w x) :=
      ((continuous_gaussianAverage hb (grid_mass_pos (n i))).comp
        (continuous_id.prodMk (continuous_const (y := x)))).measurable
    simp only [ρ]
    rw [lintegral_map (hB.mul (hG.const_mul tilt).exp).ennreal_ofReal (hEval i)]
    exact (hScreen (n i) i.1.property).single i.2 x hx
  have hPrefix (i : I) (k : ℕ) (hk : k ≤ n i) (x : ℝ) (hx : x ∈ window) :
      (∫⁻ w, ENNReal.ofReal (baseDensity (tentGridStrength (n i)) ell w x *
        Real.exp (tilt * ∑ j ∈ Finset.range (k+1), gaussianAverage b (dyadicRadius j) w x)) ∂ρ i) ≤
        ENNReal.ofReal (E * Real.exp (D * (k+1))) := by
    have hB : Measurable (fun w : WeightedProfile => baseDensity (tentGridStrength (n i)) ell w x) :=
      ((continuous_baseDensity _ ell).comp (continuous_id.prodMk (continuous_const (y := x)))).measurable
    have hG : Measurable (fun w : WeightedProfile =>
        ∑ j ∈ Finset.range (k+1), gaussianAverage b (dyadicRadius j) w x) :=
      Finset.measurable_fun_sum _ fun j _ => ((continuous_gaussianAverage hb (grid_mass_pos j)).comp
        (continuous_id.prodMk (continuous_const (y := x)))).measurable
    simp only [ρ]
    rw [lintegral_map (hB.mul (hG.const_mul tilt).exp).ennreal_ofReal (hEval i)]
    exact (hScreen (n i) i.1.property).prefixMoment i.2 k hk x hx
  obtain ⟨c₀, C₀, p, hc₀, hC₀, hp, h⟩ :=
    uniform_tent_grid_proposal_frequency W ρ n m t (fun i => grid_mass_pos (n i))
      (fun i => (grid_time_bounds (h2 i) i.2).1) (fun i => (grid_time_bounds (h2 i) i.2).2)
      (fun i => grid_initial_slab i.1.property i.2) hell hC hEnv hLow hb hTilt hE hD
      hXi hXY hLap hSingle hPrefix
  exact ⟨c₀, C₀, p, hc₀, hC₀, hp, fun k hk i => h ⟨⟨k, hk⟩, i⟩⟩

section FiniteGrid

variable {n : ℕ} [MeasurableSpace (FieldGrid n)] [BorelSpace (FieldGrid n)]

private theorem grid_energy_test_le (P : ProposalKernel) (Q : Measure (FieldGrid n))
    [IsProbabilityMeasure Q] {m ell β C : ℝ} (hm : 0 < m) (hnorm : (n : ℝ)*m ≤ 1/4)
    (hell : ell ∈ Ioo (1/2 : ℝ) 1) (hβ : 0 ≤ β) (hβα : β < 4-2*ell) (hC : 0 ≤ C)
    (hPair : ∀ i j : Fin n, j < i → ∀ v ∈ window, ∀ w ∈ window,
      sampledPairDensity P Q i j v w ≤ C * gridLag m (i.val-j.val)^(-ell) *
        (Real.sqrt m + |v-w| + Real.sqrt (gridLag m (i.val-j.val)))) :
    (∫ w, gridEnergyTest P n hm hβ w ∂Q) ≤
      1/32 + ((12*C)/(16*(1-ell))) * (2 : ℝ)^β / (1-(2 : ℝ)^(β-(4-2*ell))) := by
  rw [← integral_sampled_proposal_energy P hm hβ]
  have hDenom : 0 < 1-ell := sub_pos.mpr hell.2
  apply integral_proposalEnergy_le (sampledProposal_measurable P)
    (sampledLocation_measurable P) n hm hβ hβα (C := (12*C)/(16*(1-ell))) (by positivity) hnorm
  intro r hr _
  let f (i j : ℕ) (v w : ℝ) := if hi : i < n then
    if hj : j < n then sampledPairDensity P Q ⟨i,hi⟩ ⟨j,hj⟩ v w else 0 else 0
  refine integral_proposalCloseMass_le (sampledProposal_measurable P)
    (sampledLocation_measurable P) n hm hr hC (by linarith [hell.1]) hell.2 hnorm f ?_ ?_ ?_
  · intro i j v w
    by_cases hi : i < n
    · by_cases hj : j < n
      · simp only [f, dif_pos hi, dif_pos hj, sampledPairDensity]
        exact integral_nonneg fun z => mul_nonneg (P.nonneg _ _) (P.nonneg _ _)
      · simp [f, hi, hj]
    · simp [f, hi]
  · intro i hi j hj v hv w hw
    simpa only [f, dif_pos hi, dif_pos (hj.trans hi)] using
      hPair ⟨i,hi⟩ ⟨j,hj.trans hi⟩ hj v hv w hw
  · intro i hi j hj hlag
    simpa only [f, dif_pos hi, dif_pos (hj.trans hi)] using
      (sampled_close_pair_probability P Q (i := ⟨i,hi⟩) (j := ⟨j,hj.trans hi⟩)
        hj hm.le hlag).le

private theorem sampled_strict_retention_probability (P : ProposalKernel)
    (Q : Measure (FieldGrid n)) [IsProbabilityMeasure Q] {m β K p : ℝ}
    (hm : 0 ≤ m) (hnorm : (n : ℝ)*m = 1/4) (hp : 0 ≤ p) :
    let g := fun z => gridMass m (gridAccepted (sampledProposal P n) (sampledLocation P n) n m β K z)
    (p/8 ≤ ∫ z, g z ∂Q.prod (uniformGrid n)) →
      p/4 ≤ (Q.prod (uniformGrid n)).real {z | p/16 < g z} := by
  dsimp only
  intro hmean
  let S := gridAccepted (sampledProposal P n) (sampledLocation P n) n m β K
  let g := fun z => gridMass m (S z)
  have hs (z) : S z ⊆ range n := fun i hi => mem_range.mpr (lt_of_mem_accepted hi)
  have hg : Measurable g := by
    classical
    have hpnt (z) : (range n).filter (fun i => i ∈ S z) = S z := by
      ext i
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hs z h,h⟩⟩
    have hsum : g = fun z => ∑ i ∈ range n, {v | i ∈ S v}.indicator (fun _ => m) z := by
      funext z
      simp only [← sum_filter, indicator_apply, mem_setOf_eq, hpnt, sum_const, nsmul_eq_mul, g, gridMass]
    rw [hsum]
    exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator
      (gridAccepted_measurable (sampledProposal_measurable P) (sampledLocation_measurable P) n m β K i)
  have h₀ (z) : 0 ≤ g z := mul_nonneg (Nat.cast_nonneg _) hm
  have h₁ (z) : g z ≤ 1/4 := calc
    _ ≤ (n : ℝ)*m := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_le_card (hs z)).trans_eq (card_range n)) hm
    _ = _ := hnorm
  let A := {z | p/16 < g z}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hg
  let R := Q.prod (uniformGrid n)
  have hgI : Integrable g R :=
    (integrable_const (1/4 : ℝ)).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (h₀ z)]; exact h₁ z)
  have hc : Integrable (fun z => p/16 + A.indicator (fun _ => (1/4 : ℝ)) z) R :=
    (integrable_const _).add ((integrable_const _).indicator hA)
  have hbound := integral_mono hgI hc (fun z => by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      exact (h₁ z).trans (le_add_of_nonneg_left (by positivity))
    · rw [indicator_of_notMem hz, add_zero]
      exact le_of_not_gt hz)
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),
    integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul,
    integral_indicator hA, setIntegral_const, smul_eq_mul] at hbound
  change p/4 ≤ R.real A
  change p/8 ≤ ∫ z, g z ∂R at hmean
  linarith

end FiniteGrid

/-- The law of the exact tent candidate grid obtained from an unforced
weight-one continuous path law. -/
noncomputable def tentGridPathLaw (N : ℕ) [MeasurableSpace (FieldGrid (tentGridSize N))]
    [BorelSpace (FieldGrid (tentGridSize N))]
    [MeasurableSpace C(Ici (0 : ℝ), WeightedProfile)]
    [OpensMeasurableSpace C(Ici (0 : ℝ), WeightedProfile)]
    (μ : ProbabilityMeasure C(Ici (0 : ℝ), WeightedProfile)) :
    ProbabilityMeasure (FieldGrid (tentGridSize N)) :=
  μ.map (continuous_restrictGrid (proposalTimes (tentGridSize N) (grid_mass_pos N).le)).measurable.aemeasurable

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
/-- The restriction of the weighted image reads the original unforced
field at the archived proposal time and spatial point. -/
theorem fieldValue_tentGrid_restrict (N : ℕ) (v : ℝ → ℝ → ℝ) (hv : TemperedPath v)
    (hn : ∀ t ≥ 0, ∀ x, 0 ≤ v t x) (j : Fin (tentGridSize N)) (x : ℝ) :
    fieldValue (restrictGrid (proposalTimes (tentGridSize N) (grid_mass_pos N).le)
      (temperedWeightedPath v hv) j) x = v (tentGridTime N j) x :=
  fieldValue_temperedWeightedPath v hv hn
    (proposalTimes (tentGridSize N) (grid_mass_pos N).le j) x

/-- One packing threshold works for all depths with the same spectral
constants and probability margin. -/
noncomputable def tentGridPackingThreshold (ell C β p : ℝ) : ℝ :=
  let A := C*(∫ z, tent z)*C*((∫ z, tent z)+(2+1/(ell-1/2)))
  let H := (C*Real.sqrt (Real.pi/(1/3))*A)*max 1 (Real.sqrt (2*(1/3 : ℝ)))⁻¹
  let B := 1/32 + ((12*H)/(16*(1-ell))) * (2 : ℝ)^β / (1-(2 : ℝ)^(β-(4-2*ell)))
  1+16*B/p

set_option maxHeartbeats 850000 in
/-- A preassigned marginal margin and the two-time bound give a
retained margin under finite-grid convergence. -/
theorem eventually_tent_grid_retained_mass_of_marginal
    {ι : Type*} {l : Filter ι} {Qs : ι → ProbabilityMeasure (FieldGrid (tentGridSize N))}
    {Qlim : ProbabilityMeasure (FieldGrid (tentGridSize N))}
    (hGrid : Tendsto Qs l (𝓝 Qlim)) (W : PhysicalBridgeDrivingLaw ν) (hN : 3 ≤ N)
    (hLaw : TentGridFieldLaw (N := N) (Qlim : Measure _))
    {ell C β b c₀ C₀ p : ℝ} (hell : ell ∈ Ioo (1/2 : ℝ) 1) (hC : 0 < C)
    (hEnv : PhysicalSingleProposalEnvelope ell C) (hβ : 0 ≤ β) (hβα : β < 4-2*ell)
    (hb : 0 < b) (hp : 0 < p)
    (hMarginal : ∀ i : Fin (tentGridSize N), p ≤ ∫ w,
      (screenedKernel N (grid_mass_pos N) hb (grid_strength_pos N) c₀ C₀ ell).oneProposal w
        ∂((Qlim : Measure (FieldGrid (tentGridSize N))).map (fun z : FieldGrid (tentGridSize N) => z i))) :
      let K := tentGridPackingThreshold ell C β p
      0 < K ∧
      let P := screenedKernel N (grid_mass_pos N) hb (grid_strength_pos N) c₀ C₀ ell
      let g := fun z => gridMass (dyadicRadius N)
        (gridAccepted (sampledProposal P (tentGridSize N)) (sampledLocation P (tentGridSize N))
          (tentGridSize N) (dyadicRadius N) β K z)
      ∀ᶠ i in l,
        let R := (Qs i : Measure _).prod (uniformGrid (tentGridSize N))
        p/8 ≤ (∫ z, g z ∂R) ∧ p/4 ≤ R.real {z | p/16 < g z} := by
  let n := tentGridSize N
  let m := dyadicRadius N
  let Q : Measure (FieldGrid n) := Qlim
  letI : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have hN' : 2 ≤ N := by omega
  have hnorm : (n : ℝ)*m = 1/4 := dyadic_grid_normalization N hN'
  have hm : 0 < m := grid_mass_pos N
  let P := screenedKernel N hm hb (grid_strength_pos N) c₀ C₀ ell
  let A := C*(∫ z, tent z)*C*((∫ z, tent z)+(2+1/(ell-1/2)))
  let H := (C*Real.sqrt (Real.pi/(1/3))*A)*max 1 (Real.sqrt (2*(1/3 : ℝ)))⁻¹
  let B := 1/32 + ((12*H)/(16*(1-ell))) * (2 : ℝ)^β / (1-(2 : ℝ)^(β-(4-2*ell)))
  let K := tentGridPackingThreshold ell C β p
  have hKdef : K = 1+16*B/p := rfl
  have hH : 0 ≤ H := by
    have hM : 0 ≤ ∫ z, tent z := integral_nonneg tent_nonneg
    have hδ : 0 < ell-1/2 := sub_pos.mpr hell.1
    dsimp [H,A]
    positivity
  have hB : 0 ≤ B := by
    have h₁ : 0 < 1-ell := sub_pos.mpr hell.2
    have h₂ : 0 < 1-(2 : ℝ)^(β-(4-2*ell)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hβα))
    dsimp [B]
    positivity
  have hK : 0 < K := by rw [hKdef]; positivity
  have hthr : B/K ≤ p/16 := by
    rw [div_le_iff₀ hK]
    have he : (p/16)*K = p/16 + B := by rw [hKdef]; field_simp
    rw [he]
    linarith
  have hProposed : p/4 ≤ ∫ w, gridProposalTest P n m w ∂Q := by
    have hbnd := sampled_proposed_mass_of_marginal_moments Q P hm.le hMarginal
    rw [integral_sampled_proposal_mass, mul_comm m (n : ℝ), hnorm] at hbnd
    linarith
  have hEnergy : (∫ w, gridEnergyTest P n hm hβ w ∂Q) / K ≤ p/16 :=
    (div_le_div_of_nonneg_right (grid_energy_test_le P Q hm hnorm.le hell hβ hβα hH
      (tent_grid_sampled_pair_upper W Q hN' hLaw hell hC.le hEnv hb c₀ C₀)) hK.le).trans hthr
  refine ⟨hK, ?_⟩
  dsimp only
  filter_upwards [eventually_sampled_retention hGrid P hm hβ hK hp hProposed hEnergy] with i hi
  exact ⟨hi, sampled_strict_retention_probability P (Qs i : Measure _)
    hm.le hnorm hp.le hi⟩

/-- Exact grid laws and finite-grid convergence give the retained margin. -/
theorem eventually_tent_grid_retained_mass_of_grid
    {ι : Type*} {l : Filter ι} {Qs : ι → ProbabilityMeasure (FieldGrid (tentGridSize N))}
    {Qlim : ProbabilityMeasure (FieldGrid (tentGridSize N))}
    (hGrid : Tendsto Qs l (𝓝 Qlim)) (W : PhysicalBridgeDrivingLaw ν) (hN : 3 ≤ N)
    (hLaw : TentGridFieldLaw (N := N) (Qlim : Measure _))
    {ell C β b tilt E D : ℝ} (hell : ell ∈ Ioo (1/2 : ℝ) 1) (hC : 0 < C)
    (hEnv : PhysicalSingleProposalEnvelope ell C) (hLow : PhysicalProposalCompactLower ell)
    (hβ : 0 ≤ β) (hβα : β < 4-2*ell)
    (hb : 0 < b) (hTilt : 0 < tilt) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hScreen : TentGridScreenLaw (N := N) (Qlim : Measure _) ell b tilt E D) :
    ∃ c₀ C₀ p K : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < p ∧ 0 < K ∧
      let P := screenedKernel N (grid_mass_pos N) hb (grid_strength_pos N) c₀ C₀ ell
      let g := fun z => gridMass (dyadicRadius N)
        (gridAccepted (sampledProposal P (tentGridSize N)) (sampledLocation P (tentGridSize N))
          (tentGridSize N) (dyadicRadius N) β K z)
      ∀ᶠ i in l,
        let R := (Qs i : Measure _).prod (uniformGrid (tentGridSize N))
        p/8 ≤ (∫ z, g z ∂R) ∧ p/4 ≤ R.real {z | p/16 < g z} := by
  obtain ⟨c₀, C₀, p, hc₀, hC₀, hp, hMarginal⟩ :=
    tent_grid_limiting_marginals W (Qlim : Measure _) hN hLaw hell hC hEnv hLow hb hTilt hE hD hScreen
  obtain ⟨hK, h⟩ := eventually_tent_grid_retained_mass_of_marginal hGrid W hN hLaw
    hell hC hEnv hβ hβα hb hp hMarginal
  exact ⟨c₀, C₀, p, tentGridPackingThreshold ell C β p, hc₀, hC₀, hp, hK, h⟩

/-- Weak convergence of the full weighted paths supplies finite-grid convergence. -/
theorem eventually_tent_grid_retained_mass
    [MeasurableSpace C(Ici (0 : ℝ), WeightedProfile)]
    [OpensMeasurableSpace C(Ici (0 : ℝ), WeightedProfile)]
    {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure C(Ici (0 : ℝ), WeightedProfile)}
    {μ : ProbabilityMeasure C(Ici (0 : ℝ), WeightedProfile)}
    (hμ : Tendsto μs l (𝓝 μ)) (W : PhysicalBridgeDrivingLaw ν) (hN : 3 ≤ N)
    (hLaw : TentGridFieldLaw (N := N) (tentGridPathLaw N μ : Measure _))
    {ell C β b tilt E D : ℝ} (hell : ell ∈ Ioo (1/2 : ℝ) 1) (hC : 0 < C)
    (hEnv : PhysicalSingleProposalEnvelope ell C) (hLow : PhysicalProposalCompactLower ell)
    (hβ : 0 ≤ β) (hβα : β < 4-2*ell)
    (hb : 0 < b) (hTilt : 0 < tilt) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hScreen : TentGridScreenLaw (N := N) (tentGridPathLaw N μ : Measure _) ell b tilt E D) :
    ∃ c₀ C₀ p K : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < p ∧ 0 < K ∧
      let P := screenedKernel N (grid_mass_pos N) hb (grid_strength_pos N) c₀ C₀ ell
      let g := fun z => gridMass (dyadicRadius N)
        (gridAccepted (sampledProposal P (tentGridSize N)) (sampledLocation P (tentGridSize N))
          (tentGridSize N) (dyadicRadius N) β K z)
      ∀ᶠ i in l,
        let R := (tentGridPathLaw N (μs i) : Measure _).prod (uniformGrid (tentGridSize N))
        p/8 ≤ (∫ z, g z ∂R) ∧ p/4 ≤ R.real {z | p/16 < g z} := by
  have hm : 0 ≤ dyadicRadius N := (grid_mass_pos N).le
  have hGrid : Tendsto (fun i => tentGridPathLaw N (μs i)) l (𝓝 (tentGridPathLaw N μ)) :=
    restrictGrid_law_tendsto (proposalTimes (tentGridSize N) hm) hμ
  exact eventually_tent_grid_retained_mass_of_grid hGrid W hN hLaw hell hC hEnv hLow
    hβ hβα hb hTilt hE hD hScreen

end SBM.SelectionSampler
