import SBM.SelectionSampledRetention

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SBM.SelectionSampler

open SBM SBM.SelectionLimit SBM.SelectionPacking
open SBM.SelectionProposalPhysicalMoments SBM.SelectionTwoTimeLaplace SBM.SelectionFinitePointMild

variable [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile]
variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

/-- Number of candidate times between one and two on the archived (4m) grid. -/
def tentGridSize (N : ℕ) : ℕ := 2^(N-2)

/-- Candidate times for the tent-start selection law. -/
noncomputable def tentGridTime (N : ℕ) (i : Fin (tentGridSize N)) : ℝ := gridTime (dyadicRadius N) i

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
/-- A later candidate has exactly the lag used in the packing metric. -/
theorem tentGridTime_sub_eq_lag {N : ℕ} {i j : Fin (tentGridSize N)} (hij : j ≤ i) :
    tentGridTime N i - tentGridTime N j = gridLag (dyadicRadius N) (i.val-j.val) := by
  simp only [tentGridTime, gridTime, gridLag, Nat.cast_sub (show j.val ≤ i.val from hij)]
  ring

/-- Screening strength at the archived scale. -/
noncomputable def tentGridStrength (N : ℕ) : ℝ := (Real.sqrt (dyadicRadius N))⁻¹

variable {N : ℕ} [m₀ : MeasurableSpace (FieldGrid (tentGridSize N))]
variable [OpensMeasurableSpace (FieldGrid (tentGridSize N))]

local notation "window" => Icc (-1 : ℝ) 1

/-- The exact same-time and conditional Laplace identities used on
the candidate grid, together with the two unforced point moments.
The conditional law is tested against the actual earlier profile. -/
structure TentGridFieldLaw (Q : Measure (FieldGrid (tentGridSize N))) : Prop where
  firstMoment : ∀ i x, x ∈ window → Integrable (fun w => fieldValue (w i) x) Q
  productMoment : ∀ i x, x ∈ window → ∀ y,
    Integrable (fun w => fieldValue (w i) x * fieldValue (w i) y) Q
  twoAtomLaplace : ∀ i x, x ∈ window → ∀ y a b, tentGridStrength N ≤ a → 0 ≤ b →
    ∀ {V : ℝ × ℝ → ℝ}, IsFinitePointLimit
      (Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false a) true b)
      (fun k => if k then y else x) V →
    (∫ w, Real.exp (-(a * fieldValue (w i) x+b * fieldValue (w i) y)) ∂Q) =
      Real.exp (-(∫ z, tent z * V (tentGridTime N i,z)))
  conditionalPointLaplace : ∀ i j : Fin (tentGridSize N), j < i → ∀ y ∈ window,
    ∃ M : MeasurableSpace (FieldGrid (tentGridSize N)), M ≤ m₀ ∧
      @Measurable (FieldGrid (tentGridSize N)) WeightedProfile M _ (fun w => w j) ∧
      ∀ a ≥ tentGridStrength N, ∀ {V : ℝ × ℝ → ℝ}, IsPointSourceLimit a y V →
        Q[(fun w => Real.exp (-(a * fieldValue (w i) y))) | M] =ᵐ[Q] fun w =>
          Real.exp (-(∫ z, fieldValue (w j) z * V (gridLag (dyadicRadius N) (i.val-j.val),z)))

/-- The single-scale and prefix exponential moment inputs to the cutoff
on the same actual field law. No frequency or separation is assumed. -/
structure TentGridScreenLaw (Q : Measure (FieldGrid (tentGridSize N)))
    (ell b tilt E D : ℝ) : Prop where
  single : ∀ i x, x ∈ window →
    (∫⁻ w, ENNReal.ofReal (baseDensity (tentGridStrength N) ell (w i) x *
      Real.exp (tilt * gaussianAverage b (dyadicRadius N) (w i) x)) ∂Q) ≤ ENNReal.ofReal E
  prefixMoment : ∀ i k, k ≤ N → ∀ x ∈ window,
    (∫⁻ w, ENNReal.ofReal (baseDensity (tentGridStrength N) ell (w i) x *
      Real.exp (tilt * ∑ j ∈ Finset.range (k+1), gaussianAverage b (dyadicRadius j) (w i) x)) ∂Q) ≤
      ENNReal.ofReal (E * Real.exp (D*(k+1)))

private theorem field_eval_measurable (x : ℝ) : Measurable (fun w : WeightedProfile => fieldValue w x) :=
  (continuous_fieldValue.comp (continuous_id.prodMk continuous_const)).measurable

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
private theorem grid_mass_pos (N : ℕ) : 0 < dyadicRadius N :=
  Real.rpow_pos_of_pos (by norm_num) _

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] in
private theorem grid_strength_pos (N : ℕ) : 0 < tentGridStrength N :=
  inv_pos.mpr (Real.sqrt_pos.mpr (grid_mass_pos N))

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] m₀
  [OpensMeasurableSpace (FieldGrid (tentGridSize N))] in
private theorem grid_time_bounds (hN : 2 ≤ N) (i : Fin (tentGridSize N)) :
    1 ≤ tentGridTime N i ∧ tentGridTime N i ≤ 2 := by
  have hnorm := dyadic_grid_normalization N hN
  have hidx : (i.val : ℝ) ≤ (tentGridSize N : ℝ) := by exact_mod_cast i.isLt.le
  have hmul := mul_le_mul_of_nonneg_right hidx (grid_mass_pos N).le
  have hn : (tentGridSize N : ℝ) * dyadicRadius N = 1/4 := hnorm
  change 1 ≤ 1+4*(i.val : ℝ)*dyadicRadius N ∧ 1+4*(i.val : ℝ)*dyadicRadius N ≤ 2
  exact ⟨le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg i.val)) (grid_mass_pos N).le), by nlinarith only [hmul, hn]⟩

omit [MeasurableSpace WeightedProfile] [BorelSpace WeightedProfile] m₀
  [OpensMeasurableSpace (FieldGrid (tentGridSize N))] in
private theorem grid_initial_slab (hN : 3 ≤ N) (i : Fin (tentGridSize N)) :
    8*dyadicRadius N ≤ tentGridTime N i := by
  have hsmall : dyadicRadius N ≤ (1/8 : ℝ) := by
    unfold dyadicRadius
    calc
      _ ≤ (2 : ℝ)^(-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast hN))
      _ = _ := by norm_num
  linarith [hsmall, (grid_time_bounds (by omega : 2 ≤ N) i).1]

set_option maxHeartbeats 750000 in
/-- The conditional two-time tent law bounds the actual screened,
normalized proposal pair at the precise time lag (4(i-j)m). -/
theorem tent_grid_sampled_pair_upper (W : PhysicalBridgeDrivingLaw ν)
    (Q : Measure (FieldGrid (tentGridSize N))) [IsProbabilityMeasure Q] (hN : 2 ≤ N)
    (hLaw : TentGridFieldLaw Q)
    {ell C b : ℝ} (hell : ell ∈ Ioo (1/2 : ℝ) 1) (hC : 0 ≤ C)
    (hEnv : PhysicalSingleProposalEnvelope ell C) (hb : 0 < b) (c₀ C₀ : ℝ) :
    let m := dyadicRadius N
    let A := C*(∫ z, tent z)*C*((∫ z, tent z)+(2+1/(ell-1/2)))
    let H := (C*Real.sqrt (Real.pi/(1/3))*A)*max 1 (Real.sqrt (2*(1/3 : ℝ)))⁻¹
    let P := screenedKernel N (grid_mass_pos N) hb (grid_strength_pos N) c₀ C₀ ell
    ∀ i j : Fin (tentGridSize N), j < i → ∀ x ∈ window, ∀ y ∈ window,
      sampledPairDensity P Q i j x y ≤ H * gridLag m (i.val-j.val)^(-ell) *
        (Real.sqrt m + |x-y| + Real.sqrt (gridLag m (i.val-j.val))) := by
  dsimp only
  intro i j hij x hx y hy
  let m := dyadicRadius N
  let q := tentGridStrength N
  let u := gridLag m (i.val-j.val)
  let A := C*(∫ z, tent z)*C*((∫ z, tent z)+(2+1/(ell-1/2)))
  have hA : 0 ≤ A := by
    have hM : 0 ≤ ∫ z, tent z := integral_nonneg tent_nonneg
    have hδ : 0 < ell-1/2 := sub_pos.mpr hell.1
    dsimp [A]; positivity
  have hm := grid_mass_pos N
  have hq := grid_strength_pos N
  have hu : 0 < u := by
    have h : 0 < i.val-j.val := Nat.sub_pos_of_lt hij
    dsimp [u,gridLag]
    positivity
  obtain ⟨M, hM, hj, hFuture⟩ := hLaw.conditionalPointLaplace i j hij x hx
  letI : MeasurableSpace (FieldGrid (tentGridSize N)) := m₀
  have hf := continuous_tent.integrable_of_hasCompactSupport tent_hasCompactSupport
    (μ := (volume : Measure ℝ))
  have hfB (z : ℝ) : ‖tent z‖ ≤ 1 := by simpa only [Real.norm_of_nonneg (tent_nonneg z)] using tent_le_one z
  classical
  let weights (r s : ℝ) (k : Bool) := if k then max s 0 else max r 0
  have hex (z r s : ℝ) : ∃ V : ℝ × ℝ → ℝ,
      IsFinitePointLimit (weights r s) (fun k => if k then z else y) V :=
    exists_isFinitePointLimit (fun k => by cases k <;> simp [weights])
  choose U hU using hex
  have hU' (z r : ℝ) (hr : 0 ≤ r) (s : ℝ) (hs : 0 ≤ s) :
      IsFinitePointLimit (Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false r) true s)
        (fun k => if k then z else y) (U z r s) := by
    have he : Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false r) true s =
        weights r s := by funext k; cases k <;> simp [weights,hr,hs]
    rw [he]
    exact hU z r s
  choose T hT using (fun r : ℝ => exists_isPointSourceLimit (le_max_right r 0) x)
  have hT' (r : ℝ) (hr : q ≤ r) : IsPointSourceLimit r x (T r) := by
    simpa only [max_eq_left (hq.le.trans hr)] using hT r
  have hi_m : @Measurable (FieldGrid (tentGridSize N)) WeightedProfile m₀ _ (fun w => w i) := (continuous_apply i).measurable
  have hj_m : @Measurable (FieldGrid (tentGridSize N)) WeightedProfile m₀ _ (fun w => w j) := (continuous_apply j).measurable
  have h := physical_two_time_proposal_upper
    (μ := Q) (Z := fun w => w j) (Y := fun w => fieldValue (w i) x)
    (t := tentGridTime N j) (u := u) (q := q) (y := x) (x := y)
    (U := U) (T := T) W hM hj ((field_eval_measurable x).comp hi_m) (hLaw.firstMoment i x hx)
    (ae_of_all _ fun w => fieldValue_nonneg (w i) x)
    (grid_time_bounds hN j).1 hu hq hell.1 hC hEnv hf continuous_tent.measurable tent_nonneg hfB
    (hLaw.firstMoment j y hy) (hLaw.productMoment j y hy) hU'
    (fun z r hr s hs => hLaw.twoAtomLaplace j y hy z r s hr hs (hU' z r (hq.le.trans hr) s hs))
    hT' (fun r hr => hFuture r hr (hT' r hr))
  have hBase : (∫ w, baseDensity q ell (w j) y * baseDensity q ell (w i) x ∂Q) ≤
      ((C*Real.sqrt (Real.pi/(1/3)))*u^(-ell))*(A*(q⁻¹+|y-x|+Real.sqrt (u/(2*(1/3))))) := by
    simpa only [baseDensity, neg_mul] using h
  have hScreen := integral_screened_pair_le (μ := Q) (m := m) (b := b) hj_m hi_m N hq c₀ C₀ ell y x
  have hqeq : q = m ^ (-(1/2 : ℝ)) := by
    simp only [q, m, tentGridStrength, Real.sqrt_eq_rpow, Real.rpow_neg hm.le]
  have hScale := grid_lag_bound (x := y) (y := x) (K := C) (C := A) (c := (1/3 : ℝ)) (ell := ell)
    hm hu hC hA
  rw [← hqeq] at hScale
  have he :
      sampledPairDensity (screenedKernel N hm hb hq c₀ C₀ ell) Q i j x y =
        ∫ w, proposalDensity N m b c₀ C₀ q ell (w j) y *
          proposalDensity N m b c₀ C₀ q ell (w i) x ∂Q := by
    unfold sampledPairDensity
    exact integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)
  rw [he]
  simpa only [abs_sub_comm y x] using hScreen.trans (hBase.trans hScale)


set_option maxHeartbeats 850000 in
/-- The exact laws on the archived dyadic grid give a positive
retained-mass probability for the actual uniform sampler. Both the
screen thresholds and the packing threshold are obtained in the proof. -/
theorem tent_grid_retained_mass_probability (W : PhysicalBridgeDrivingLaw ν)
    (Q : Measure (FieldGrid (tentGridSize N))) [IsProbabilityMeasure Q] (hN : 3 ≤ N)
    (hLaw : TentGridFieldLaw Q)
    {ell C β b tilt E D : ℝ} (hell : ell ∈ Ioo (1/2 : ℝ) 1) (hC : 0 < C)
    (hEnv : PhysicalSingleProposalEnvelope ell C) (hLow : PhysicalProposalCompactLower ell)
    (hβ : 0 ≤ β) (hβα : β < 4-2*ell)
    (hb : 0 < b) (hTilt : 0 < tilt) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hScreen : TentGridScreenLaw Q ell b tilt E D) :
    ∃ c₀ C₀ p K : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < p ∧ 0 < K ∧
      let P := screenedKernel N (grid_mass_pos N) hb (grid_strength_pos N) c₀ C₀ ell
      let g := fun z => gridMass (dyadicRadius N)
        (gridAccepted (sampledProposal P (tentGridSize N)) (sampledLocation P (tentGridSize N))
          (tentGridSize N) (dyadicRadius N) β K z)
      p/8 ≤ (∫ z, g z ∂Q.prod (uniformGrid (tentGridSize N))) ∧
      p/4 ≤ (Q.prod (uniformGrid (tentGridSize N))).real {z | p/16 ≤ g z} := by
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
  let P := screenedKernel N (grid_mass_pos N) hb (grid_strength_pos N) c₀ C₀ ell
  let A := C*(∫ z, tent z)*C*((∫ z, tent z)+(2+1/(ell-1/2)))
  let H := (C*Real.sqrt (Real.pi/(1/3))*A)*max 1 (Real.sqrt (2*(1/3 : ℝ)))⁻¹
  have hH : 0 ≤ H := by
    have hM : 0 ≤ ∫ z, tent z := integral_nonneg tent_nonneg
    have hδ : 0 < ell-1/2 := sub_pos.mpr hell.1
    dsimp [H,A]
    positivity
  let budget := 1/32 + ((12*H)/(16*(1-ell))) * (2 : ℝ)^β /
      (1-(2 : ℝ)^(β-(4-2*ell)))
  let K := 1+8*budget/p
  obtain ⟨hK,hMean,hEvent⟩ :=
    sampled_retention_from_density (n := n) P Q (grid_mass_pos N)
      (dyadic_grid_normalization N hN') hell hβ hβα hp hH
      hProb (tent_grid_sampled_pair_upper W Q hN' hLaw hell hC.le hEnv hb c₀ C₀)
  exact ⟨c₀,C₀,p,K,hc₀,hC₀,hp,hK,hMean,hEvent⟩

end SBM.SelectionSampler
