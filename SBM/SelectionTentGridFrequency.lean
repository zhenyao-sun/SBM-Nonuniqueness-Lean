import SBM.SelectionTranslatedMacrobox
import SBM.SelectionSamplerTests
import SBM.SelectionTwoTimeLaplace
import SBM.SelectionProposalPhysicalNormalizer
import SBM.SelectionScreenMoment

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SBM.SelectionProposalPhysicalMoments

open SBM SBM.SelectionLimit SBM.SelectionTwoTimeLaplace SBM.SelectionFinitePointMild
open SBM.SelectionProposalFrequency SBM.SelectionScreenMoment SBM.SelectionPacking

variable [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile]

local notation "window" => Icc (-1 : ℝ) 1
local notation "windowVolume" => (Measure.restrict (volume : Measure ℝ) window)

private theorem measurable_field_at (x : ℝ) : Measurable (fun w : WeightedProfile => fieldValue w x) :=
  (continuous_fieldValue.comp (continuous_id.prodMk continuous_const)).measurable

omit [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile] in
private theorem gaussian_profile_integrable {b m : ℝ} (hb : 0 < b) (hm : 0 < m)
    (w : WeightedProfile) (x : ℝ) :
    Integrable (fun y => Real.exp (-b * (y-x)^2/m) * fieldValue w y) := by
  let v := m / (2*b)
  have hv : 0 < v := by dsimp [v]; positivity
  have hi := (integrable_heatKernel_fieldValue w hv x).const_mul (Real.sqrt (2*Real.pi*v))
  refine hi.congr (ae_of_all _ fun y => ?_)
  change Real.sqrt (2*Real.pi*v) * (heatKernel v (x-y) * fieldValue w y) = _
  rw [heatKernel, if_pos hv]
  simp only [← mul_assoc, mul_inv_cancel₀ (show Real.sqrt (2*Real.pi*v) ≠ 0 by positivity), one_mul]
  congr 2
  dsimp [v]
  field_simp [hb.ne', hm.ne']
  ring

/-- Integrating the mixed moment over the moving occupation window
gives the tilted local-mass lower bound. The upper mixed moment
supplies all Fubini integrability on the same windows. -/
private theorem tilted_local_mean
    (Q : Measure WeightedProfile) [IsFiniteMeasure Q] {m q ell c A : ℝ}
    (hm : 0 < m) (hq : 0 < q) (hA : 0 ≤ A)
    (hi : ∀ x ∈ window, ∀ y, Integrable (fun w => baseDensity q ell w x * fieldValue w y) Q)
    (hU : ∀ x ∈ window, ∀ y,
      (∫ w, baseDensity q ell w x * fieldValue w y ∂Q) ≤ A*(q⁻¹+|y-x|))
    (hL : ∀ x ∈ window, ∀ y ∈ Icc (x-Real.sqrt m) (x+Real.sqrt m),
      c*Real.sqrt m ≤ ∫ w, baseDensity q ell w x * fieldValue w y ∂Q) :
    4*c ≤ ∫ p, localMass m p.1 p.2 / m ∂proposalTilt Q q ell := by
  let V (x : ℝ) := Icc (x-Real.sqrt m) (x+Real.sqrt m)
  let F (x : ℝ) (p : WeightedProfile × ℝ) := baseDensity q ell p.1 x * fieldValue p.1 p.2
  let G (p : WeightedProfile × ℝ) := baseDensity q ell p.1 p.2 * (localMass m p.1 p.2 / m)
  let C := A*(q⁻¹+Real.sqrt m)
  have hF₀ (x : ℝ) (p : WeightedProfile × ℝ) : 0 ≤ F x p :=
    mul_nonneg (baseDensity_bounds hq ell _ _).1 (fieldValue_nonneg _ _)
  have hFm (x : ℝ) : Measurable (F x) :=
    (((continuous_baseDensity q ell).comp (continuous_fst.prodMk continuous_const)).measurable).mul
      continuous_fieldValue.measurable
  have hpoint (x : ℝ) (hx : x ∈ window) (y : ℝ) (hy : y ∈ V x) :
      (∫ w, F x (w,y) ∂Q) ≤ C :=
    (hU x hx y).trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) _) hA)
  have hbox (x : ℝ) (hx : x ∈ window) : Integrable (F x) (Q.prod (volume.restrict (V x))) := by
    refine (integrable_prod_iff' (μ := Q) (ν := volume.restrict (V x)) (hFm x).aestronglyMeasurable).2
      ⟨ae_of_all _ (hi x hx), ?_⟩
    have hiC : Integrable (fun _ : ℝ => C) (volume.restrict (V x)) := integrable_const _
    refine hiC.mono' ((hFm x).stronglyMeasurable.norm.integral_prod_left' (μ := Q)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Real.norm_of_nonneg (hF₀ x (_,y))] using hpoint x hx y hy
  have hG₀ (p : WeightedProfile × ℝ) : 0 ≤ G p :=
    mul_nonneg (baseDensity_bounds hq ell _ _).1
      (div_nonneg (integral_nonneg (fieldValue_nonneg p.1)) hm.le)
  have hGm : Measurable G := (continuous_baseDensity q ell).measurable.mul
    ((continuous_localMass m).measurable.div_const m)
  have hGsec (x : ℝ) (hx : x ∈ window) : Integrable (fun w => G (w,x)) Q := by
    have h := ((hbox x hx).integral_prod_left).div_const m
    simpa only [F, G, V, localMass, integral_const_mul, mul_div_assoc] using h
  have hpair (x : ℝ) (hx : x ∈ window) :
      (∫ w, G (w,x) ∂Q) ≤ (2*Real.sqrt m)*C / m := by
    have he (w : WeightedProfile) : G (w,x) = (∫ y in V x, F x (w,y)) / m := by
      simp only [F, G, V, localMass, integral_const_mul, mul_div_assoc]
    simp_rw [he, integral_div]
    rw [integral_integral_swap (hbox x hx)]
    apply div_le_div_of_nonneg_right _ hm.le
    calc
      _ ≤ ∫ _y in V x, C :=
        setIntegral_mono_on (hbox x hx).integral_prod_right (integrable_const _) measurableSet_Icc (hpoint x hx)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg m])]
        ring
  have hjoint : Integrable G (Q.prod windowVolume) := by
    refine (integrable_prod_iff' (μ := Q) (ν := windowVolume) hGm.aestronglyMeasurable).2
      ⟨(ae_restrict_mem measurableSet_Icc).mono hGsec, ?_⟩
    have hC : Integrable (fun _ : ℝ => (2*Real.sqrt m)*C/m) windowVolume := integrable_const _
    refine hC.mono' (hGm.stronglyMeasurable.norm.integral_prod_left' (μ := Q)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Real.norm_of_nonneg (hG₀ (_,x))] using hpair x hx
  exact proposalTilt_integral_localMass_lower Q hm hq hbox hjoint hL

omit [OpensMeasurableSpace WeightedProfile] in
private theorem integral_screen_of_lintegral
    {Q : Measure WeightedProfile} {g : WeightedProfile → ℝ} (hg : Measurable g)
    (hg₀ : ∀ w, 0 ≤ g w) {E : ℝ} (hE : 0 ≤ E)
    (h : (∫⁻ w, ENNReal.ofReal (g w) ∂Q) ≤ ENNReal.ofReal E) :
    Integrable g Q ∧ (∫ w, g w ∂Q) ≤ E := by
  have h₀ := ae_of_all Q hg₀
  have hi : Integrable g Q :=
    ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h₀).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h₀ hg.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hE)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

set_option maxHeartbeats 850000 in
/-- The exact tent-start two-atom Laplace law, the unforced point
moments, and the single and prefix exponential screen estimates
give a common positive one-proposal probability across the grid.
The same physical exponent controls all three ordinary moments. -/
theorem uniform_tent_grid_proposal_frequency (W : PhysicalBridgeDrivingLaw ν)
    {I : Type*} (Q : I → Measure WeightedProfile) [∀ i, IsFiniteMeasure (Q i)]
    (N : I → ℕ) (m t : I → ℝ) (hm : ∀ i, 0 < m i) (ht₁ : ∀ i, 1 ≤ t i)
    (ht₂ : ∀ i, t i ≤ 2) (hmt : ∀ i, 8*m i ≤ t i)
    {ell C : ℝ} (hell : ell ∈ Ioo (1/2 : ℝ) 1) (hC : 0 < C)
    (hEnv : PhysicalSingleProposalEnvelope ell C) (hLow : PhysicalProposalCompactLower ell)
    {b tilt E D : ℝ} (hb : 0 < b) (htilt : 0 < tilt) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hXi : ∀ i x, x ∈ window → Integrable (fun w => fieldValue w x) (Q i))
    (hXY : ∀ i x, x ∈ window → ∀ y, Integrable (fun w => fieldValue w x * fieldValue w y) (Q i))
    (hLap : ∀ i x, x ∈ window → ∀ y r s, (Real.sqrt (m i))⁻¹ ≤ r → 0 ≤ s →
      ∀ {V : ℝ × ℝ → ℝ}, IsFinitePointLimit
        (Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false r) true s)
        (fun a => if a then y else x) V →
      (∫ w, Real.exp (-(r * fieldValue w x+s * fieldValue w y)) ∂Q i) =
        Real.exp (-(∫ z, tent z * V (t i,z))))
    (hSingle : ∀ i x, x ∈ window →
      (∫⁻ w, ENNReal.ofReal (baseDensity (Real.sqrt (m i))⁻¹ ell w x *
        Real.exp (tilt * gaussianAverage b (m i) w x)) ∂Q i) ≤ ENNReal.ofReal E)
    (hPrefix : ∀ i k, k ≤ N i → ∀ x ∈ window,
      (∫⁻ w, ENNReal.ofReal (baseDensity (Real.sqrt (m i))⁻¹ ell w x *
        Real.exp (tilt * ∑ j ∈ Finset.range (k+1), gaussianAverage b (dyadicRadius j) w x)) ∂Q i) ≤
        ENNReal.ofReal (E*Real.exp (D*(k+1)))) :
    ∃ c₀ C₀ p₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < p₀ ∧
      ∀ i, p₀ ≤ ∫ w, (screenedKernel (N i) (hm i) hb
        (inv_pos.mpr (Real.sqrt_pos.mpr (hm i))) c₀ C₀ ell).oneProposal w ∂Q i := by
  let q (i : I) := (Real.sqrt (m i))⁻¹
  have hq (i : I) : 0 < q i := inv_pos.mpr (Real.sqrt_pos.mpr (hm i))
  let P := C * (∫ z, tent z)
  let A := P * C * ((∫ z, tent z) + (2+1/(ell-1/2)))
  let S := 1/((1/12 : ℝ)*(3/2-ell)) + 1/(ell-1/2)
  let Jmax := 4*(P*P) + 4*(C*(P+P)*S)*((2 : ℝ)^(2-2*ell)/(2-2*ell))
  have hPt : 0 ≤ ∫ z, tent z := integral_nonneg tent_nonneg
  have hP : 0 ≤ P := mul_nonneg hC.le hPt
  have hδ : 0 < ell-1/2 := sub_pos.mpr hell.1
  have hS : 0 ≤ S := by
    have h : 0 < 3/2-ell := by linarith [hell.2]
    dsimp [S]
    positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hJmax : 0 ≤ Jmax := by
    have h : 0 < 2-2*ell := by linarith [hell.2]
    dsimp [Jmax]
    positivity
  have hf := continuous_tent.integrable_of_hasCompactSupport tent_hasCompactSupport
    (μ := (volume : Measure ℝ))
  have hfB (z : ℝ) : ‖tent z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (tent_nonneg z)]
    exact tent_le_one z
  classical
  let weights (r s : ℝ) (a : Bool) := if a then max s 0 else max r 0
  have hex (x y r s : ℝ) : ∃ V : ℝ × ℝ → ℝ,
      IsFinitePointLimit (weights r s) (fun a => if a then y else x) V :=
    exists_isFinitePointLimit (fun a => by cases a <;> simp [weights])
  choose U hU using hex
  have hU' (x y r : ℝ) (hr : 0 ≤ r) (s : ℝ) (hs : 0 ≤ s) :
      IsFinitePointLimit (Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false r) true s)
        (fun a => if a then y else x) (U x y r s) := by
    have he : Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false r) true s =
        weights r s := by
      funext a
      cases a <;> simp [weights, hr, hs]
    rw [he]
    exact hU x y r s
  have hLaw (i : I) (x : ℝ) (hx : x ∈ window) (y r : ℝ) (hr : q i ≤ r) (s : ℝ) (hs : 0 ≤ s) :=
    hLap i x hx y r s hr hs (hU' x y r ((hq i).le.trans hr) s hs)
  have hUpper (i : I) (x : ℝ) (hx : x ∈ window) (y : ℝ) :
      ((∫ w, baseDensity (q i) ell w x ∂Q i) ≤ P) ∧
      Integrable (fun w => baseDensity (q i) ell w x * fieldValue w y) (Q i) ∧
      (∫ w, baseDensity (q i) ell w x * fieldValue w y ∂Q i) ≤ A*((q i)⁻¹+|y-x|) := by
    have h := atomic_one_point_upper (μ := Q i) (U := U x y)
      (z := fun a : Bool => if a then y else x) (i := false) (j := true)
      W (measurable_field_at x) (measurable_field_at y)
      (ae_of_all _ fun w => fieldValue_nonneg w x) (ae_of_all _ fun w => fieldValue_nonneg w y)
      (hXi i x hx) (hXY i x hx y) (by decide) (ht₁ i) (hq i) hell.1 hC.le
      (hU' x y) hf continuous_tent.measurable tent_nonneg hfB (hLaw i x hx y) hEnv
    simpa only [P, A, baseDensity, neg_mul, Bool.false_eq_true, if_false, if_true] using h
  obtain ⟨c,hc,hLower⟩ := physical_translated_tent_macrobox_lower W (by linarith [hell.1]) hLow
  have hLower' (i : I) (x : ℝ) (hx : x ∈ window) (y : ℝ)
      (hy : y ∈ Icc (x-Real.sqrt (m i)) (x+Real.sqrt (m i))) :
      c*Real.sqrt (m i) ≤ ∫ w, baseDensity (q i) ell w x * fieldValue w y ∂Q i := by
    have hNear : |y-x| ≤ Real.sqrt (m i) := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h :=
      hLower (hm i) (hmt i) (ht₁ i) (ht₂ i) (abs_le.mpr hx) hNear
        (μ := Q i) (U := U x y) (measurable_field_at x) (measurable_field_at y)
        (ae_of_all _ fun w => fieldValue_nonneg w x) (ae_of_all _ fun w => fieldValue_nonneg w y)
        (hXi i x hx) (hXY i x hx y) (hU' x y) (hLaw i x hx y)
    refine h.trans_eq ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun w => by simp only [baseDensity, neg_mul, q]; ring
  have hMean (i : I) : 4*c ≤ ∫ p, localMass (m i) p.1 p.2 / (m i) ∂proposalTilt (Q i) (q i) ell :=
    tilted_local_mean (Q i) (hm i) (hq i) hA
      (fun x hx y => (hUpper i x hx y).2.1) (fun x hx y => (hUpper i x hx y).2.2) (hLower' i)
  have hMass (i : I) : (proposalTilt (Q i) (q i) ell).real univ ≤ 1+2*P := by
    have h := (proposalTilt_screen_upper (Q := Q i) (W := fun _ => 0) (hq i) measurable_const
      (fun x hx => by
        simp only [Real.exp_zero, mul_one]
        exact (integrable_const (q i ^ (2*ell) / q i)).mono'
          ((continuous_baseDensity (q i) ell).comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
          (ae_of_all _ fun w => by
            rw [Real.norm_of_nonneg (baseDensity_bounds (hq i) ell w x).1]
            exact (baseDensity_bounds (hq i) ell w x).2))
      (fun x hx => by simpa only [Real.exp_zero, mul_one] using (hUpper i x hx x).1)).2
    simpa only [Real.exp_zero, integral_const, smul_eq_mul, mul_one] using h.trans (le_add_of_nonneg_left zero_le_one)
  have hNorm (i : I) : (∫ w, densityNormalizer (q i) ell w ^ 2 ∂Q i) ≤ Jmax :=
    physical_proposal_normalizer_second_moment (ρ := Q i) W (hq i) (ht₁ i) hell hC.le hEnv
      hf continuous_tent.measurable tent_nonneg hfB (hXi i)
      (fun x hx y _ _ => hXY i x hx y) hU'
      (fun x hx y _ _ r hr s hs => hLaw i x hx y r hr s ((hq i).le.trans hs))
  have hSingleTilt (i : I) :
      let G := fun p : WeightedProfile × ℝ => Real.exp (tilt * gaussianAverage b (m i) p.1 p.2)
      Integrable G (proposalTilt (Q i) (q i) ell) ∧
      (∫ p, G p ∂proposalTilt (Q i) (q i) ell) ≤ 2*E := by
    have hmW := (continuous_gaussianAverage hb (hm i)).measurable.const_mul tilt
    have hsec (x : ℝ) (hx : x ∈ window) :=
      integral_screen_of_lintegral
        ((((continuous_baseDensity (q i) ell).comp (continuous_id.prodMk continuous_const)).measurable).mul
          ((hmW.comp (measurable_id.prodMk measurable_const)).exp))
        (fun w => mul_nonneg (baseDensity_bounds (hq i) ell w x).1 (Real.exp_pos _).le)
        hE (hSingle i x hx)
    exact proposalTilt_screen_upper (Q := Q i) (hq i) hmW
      (fun x hx => (hsec x hx).1) (fun x hx => (hsec x hx).2)
  have hPrefixTilt (i : I) (k : ℕ) (hk : k ≤ N i) :
      let G := fun p : WeightedProfile × ℝ => Real.exp
        (tilt * ∑ j ∈ Finset.range (k+1), gaussianAverage b (dyadicRadius j) p.1 p.2)
      Integrable G (proposalTilt (Q i) (q i) ell) ∧
      (∫ p, G p ∂proposalTilt (Q i) (q i) ell) ≤ (2*E)*Real.exp (D*(k+1)) := by
    have hmW : Measurable (fun p : WeightedProfile × ℝ =>
        tilt * ∑ j ∈ Finset.range (k+1), gaussianAverage b (dyadicRadius j) p.1 p.2) := by
      apply Measurable.const_mul
      apply Finset.measurable_fun_sum
      intro j _
      exact (continuous_gaussianAverage hb (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).measurable
    have hsec (x : ℝ) (hx : x ∈ window) :=
      integral_screen_of_lintegral
        ((((continuous_baseDensity (q i) ell).comp (continuous_id.prodMk continuous_const)).measurable).mul
          ((hmW.comp (measurable_id.prodMk measurable_const)).exp))
        (fun w => mul_nonneg (baseDensity_bounds (hq i) ell w x).1 (Real.exp_pos _).le)
        (mul_nonneg hE (Real.exp_pos _).le) (hPrefix i k hk x hx)
    obtain ⟨hi,hb⟩ := proposalTilt_screen_upper (Q := Q i) (hq i) hmW
      (fun x hx => (hsec x hx).1) (fun x hx => (hsec x hx).2)
    exact ⟨hi, hb.trans_eq (by ring)⟩
  exact uniform_oneProposal_lower Q N m q hm hq hb htilt (by positivity : 0 < 4*c)
    (by positivity : 0 < 1+2*P) (by positivity : 0 ≤ 2*E) hD hJmax
    (fun i w x => gaussian_profile_integrable hb (hm i) w x)
    hMass hMean hNorm (fun i => (hSingleTilt i).1) (fun i => (hSingleTilt i).2)
    (fun i k hk => (hPrefixTilt i k hk).1) (fun i k hk => (hPrefixTilt i k hk).2)


/-- Transfer the proved marginal lower bound to the actual uniform
sampler's total proposed mass on the finite grid. -/
theorem sampled_proposed_mass_of_marginal_moments [BorelSpace WeightedProfile]
    {n : ℕ} [MeasurableSpace (FieldGrid n)] [OpensMeasurableSpace (FieldGrid n)]
    (Q : Measure (FieldGrid n)) [IsProbabilityMeasure Q]
    (P : ProposalKernel) {m p : ℝ} (hm : 0 ≤ m)
    (hMarginal : ∀ i : Fin n, p ≤ ∫ w, P.oneProposal w ∂Q.map (fun v => v i)) :
    m * (n : ℝ) * p ≤
      ∫ z, SBM.SelectionPacking.gridMass m
        (SBM.SelectionPacking.gridProposals (SBM.SelectionSampler.sampledProposal P n) n z)
        ∂Q.prod (SBM.SelectionSampler.uniformGrid n) := by
  rw [SBM.SelectionSampler.integral_sampled_proposal_mass P m]
  simp_rw [gridProposalTest_apply, integral_const_mul]
  have hi (i : Fin n) : Integrable (fun w : FieldGrid n => P.oneProposal (w i)) Q :=
    (BoundedContinuousFunction.compContinuous P.oneProposal ⟨fun v : FieldGrid n => v i, continuous_apply i⟩).integrable Q
  rw [integral_finset_sum _ (fun i _ => hi i)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  have hs : (∑ _i : Fin n, p) = (n : ℝ) * p := by simp [nsmul_eq_mul]
  rw [← hs]
  apply Finset.sum_le_sum
  intro i _
  have hEval : Measurable (fun w : FieldGrid n => w i) := (continuous_apply i).measurable
  rw [← integral_map hEval.aemeasurable P.oneProposal.continuous.measurable.aestronglyMeasurable]
  exact hMarginal i

end SBM.SelectionProposalPhysicalMoments
