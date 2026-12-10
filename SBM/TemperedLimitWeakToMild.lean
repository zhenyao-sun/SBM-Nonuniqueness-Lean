import SBM.TemperedReplayWalshLimit
import SBM.TemperedLimitConvolution
import SBM.BoundedWeakHeatUniqueness
import SBM.TestedHeatEventProjection
import SBM.WalshTestedField
import SBM.TestedFreeHeat

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

private theorem firstMoment_le_one_add_second {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {M : ℝ}
    (hf : Measurable f)
    (h : Integrable (fun ω => f ω ^ 2) P ∧ (∫ ω, f ω ^ 2 ∂P) ≤ M) :
    Integrable f P ∧ (∫ ω, |f ω| ∂P) ≤ 1 + M := by
  have hi := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h.1).integrable (by norm_num)
  refine ⟨hi, ?_⟩
  have hL (ω : Ω) : |f ω| ≤ 1 + f ω ^ 2 := by
    nlinarith [sq_abs (f ω), sq_nonneg (|f ω| - 1 / 2)]
  refine (integral_mono hi.abs ((integrable_const (1 : ℝ)).add h.1) hL).trans ?_
  change (∫ ω, (1 : ℝ) + f ω ^ 2 ∂P) ≤ 1 + M
  rw [integral_add (integrable_const _) h.1]
  simpa using add_le_add_left h.2 1

private theorem ae_noiseProduct_time_ne {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (t : ℝ) :
    ∀ᵐ z ∂noiseProductMeasure P, z.2.1 ≠ t := by
  have h : ∀ᵐ r : ℝ ∂volume, r ≠ t := by
    rw [ae_iff]
    simpa only [not_ne_iff, setOf_eq_eq_singleton] using (measure_singleton (μ := volume) t)
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).ae h
  have h₂ := h₁.filter_mono (ae_mono (Measure.restrict_le_self
    (s := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))))
  exact (Measure.quasiMeasurePreserving_snd (μ := P) (ν := intensity)).ae h₂

set_option maxHeartbeats 2400000 in
/-- The compactly tested Walsh equations imply the pointwise mild
equation by uniqueness of the bounded deterministic heat equation
for all event means of the residual. -/
theorem exists_temperedLimit_pointwiseMild
    (μ : Measure TemperedJointLawSpace) [IsProbabilityMeasure μ]
    (W : WhiteNoise (temperedLimitBasis μ)) (hEq : HasTentTestedWalshEquations μ W)
    (j : Fin 2) (H : ℝ≥0) {M : ℝ} (hM : 0 ≤ M)
    (hPoint : ∀ r ∈ Icc 0 (H : ℝ), ∀ x,
      Integrable (fun q => (temperedJointField j q).testedValue r x ^ 4) μ ∧
        (∫ q, (temperedJointField j q).testedValue r x ^ 4 ∂μ) ≤ M)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x) :
    letI : IsProbabilityMeasure μ.completion :=
      ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
    let U (q : TemperedLimitSample μ) (t x : ℝ) := (temperedJointField j q).testedValue t x
    ∀ t ∈ Ioc 0 (H : ℝ), ∀ x, ∃ g : PredictableL2 (temperedLimitBasis μ),
      g.val = convolutionIntegrand U t x ∧
      (fun q => U q t x) =ᵐ[μ.completion] fun q => heatFlow tent t x + W.walshIntegral.integral g q := by
  letI : IsProbabilityMeasure μ.completion :=
    ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  intro U
  let Ω := TemperedLimitSample μ
  let P := μ.completion
  let F := temperedLimitBasis μ
  let I : Ω → TemperedJointLawSpace := id
  have hI := measurePreserving_temperedLimitSample μ
  have hUjoint : Measurable (fun z : Ω × SpaceTime => U z.1 z.2.1 z.2.2) :=
    TemperedPathSpace.continuous_testedValue.measurable.comp
      (((continuous_temperedJointField j).measurable.comp (hI.measurable.comp measurable_fst)).prodMk measurable_snd)
  let a := clampTime (H : ℝ)
  have ha (r : ℝ) : a r ∈ Icc 0 (H : ℝ) := clampTime_mem_Icc H.coe_nonneg r
  have haEq (r : ℝ) (hr : r ∈ Icc 0 (H : ℝ)) : a r = r := clampTime_eq_self hr
  let U₀ (ω : Ω) (t x : ℝ) := U ω (a t) x
  have hTrim : Measurable (fun z : Ω × SpaceTime => (z.1, (a z.2.1, z.2.2))) :=
    measurable_fst.prodMk (((continuous_clampTime H).measurable.comp measurable_snd.fst).prodMk measurable_snd.snd)
  have hU₀ : Measurable (fun z : Ω × SpaceTime => U₀ z.1 z.2.1 z.2.2) := hUjoint.comp hTrim
  have hmU (r x : ℝ) : Measurable (fun ω => U₀ ω r x) :=
    hU₀.comp (measurable_id.prodMk (measurable_const (a := (r, x))))
  have hU₂ (r x : ℝ) : Integrable (fun ω => U₀ ω r x ^ 2) P ∧
      (∫ ω, U₀ ω r x ^ 2 ∂P) ≤ 1 + M := by
    let X (q : TemperedJointLawSpace) := (temperedJointField j q).testedValue (a r) x
    have hm : Measurable X :=
      (TemperedPathSpace.continuous_testedValue.comp
        ((continuous_temperedJointField j).prodMk (continuous_const (y := (a r, x))))).measurable
    obtain ⟨hi, hb⟩ := secondMoment_of_fourthMoment hm (hPoint (a r) (ha r) x)
    refine ⟨hI.integrable_comp_of_integrable hi, ?_⟩
    have he := integral_map hI.measurable.aemeasurable
      (μ := P) (f := fun q => X q ^ 2)
      (by rw [hI.map_eq]; exact (hm.pow_const 2).aestronglyMeasurable)
    rw [hI.map_eq] at he
    exact he.symm.trans_le hb
  have hU₁ (r x : ℝ) := firstMoment_le_one_add_second (hmU r x) (hU₂ r x)
  obtain ⟨c, hc, hcEq, hci, hcb⟩ := exists_temperedLimit_squareRootIntegrands μ j hM hPoint
  let g (p : ℝ≥0 × ℝ) : PredictableL2 F :=
    PredictableL2.ofHeatWeight p.1.coe_nonneg p.2 c hc hci hcb
  obtain ⟨S, hS, hS₀, hSVersion, hS₂, hSMean⟩ :=
    W.exists_walshConvolution_eventMeans H c hc (by linarith : 0 ≤ 2 + M) hci hcb
  let S₀ (ω : Ω) (t x : ℝ) := S ω (a t) x
  have hS₀joint : Measurable (fun z : Ω × SpaceTime => S₀ z.1 z.2.1 z.2.2) := hS.comp hTrim
  have hS₁ (t x : ℝ) : Integrable (fun ω => S₀ ω t x) P ∧
      (∫ ω, |S₀ ω t x| ∂P) ≤ 1 + (2 + M) * (Real.sqrt H / Real.sqrt Real.pi) :=
    firstMoment_le_one_add_second
      (hS₀joint.comp (measurable_id.prodMk (measurable_const (a := (t, x))))) (hS₂ (a t) (ha t) x)
  have hUmean (A : Set Ω) :
      Continuous (fun p : SpaceTime => ∫ ω in A, U₀ ω p.1 p.2 ∂P) := by
    refine continuous_setIntegral_of_path_continuity (U := fun (p : SpaceTime) (ω : Ω) => U₀ ω p.1 p.2)
      ?_ (fun p => hmU p.1 p.2)
      (by linarith : 0 ≤ 1 + M) (fun p => hU₂ p.1 p.2) A
    intro ω
    exact TemperedPathSpace.continuous_testedValue.comp
      (continuous_const.prodMk (((continuous_clampTime H).comp continuous_fst).prodMk continuous_snd))
  have hfB (x : ℝ) : |tent x| ≤ 1 := by rw [abs_of_nonneg (tent_nonneg x)]; exact tent_le_one x
  have hfI : Integrable tent := continuous_tent.integrable_of_hasCompactSupport tent_hasCompactSupport
  have hdC : Continuous (fun p : SpaceTime => heatFlow tent (a p.1) p.2) :=
    (continuousOn_heatFlow_closed continuous_tent hfB).comp_continuous
      (((continuous_clampTime H).comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨(ha p.1).1, mem_univ _⟩)
  have hInitΩ (x : ℝ) : (fun ω : Ω => U ω 0 x) =ᵐ[P] fun _ => tent x := by
    have he : (fun q : TemperedJointLawSpace => (temperedJointField j q).testedValue 0 x) =ᵐ[μ] fun _ => tent x :=
      hInit.mono fun _ h => h x
    exact he.comp_tendsto hI.quasiMeasurePreserving.tendsto_ae
  have hAeq (A : Set Ω) (hA : MeasurableSet A) :
      ∀ t ∈ Icc 0 (H : ℝ), ∀ x,
        (∫ ω in A, U ω t x ∂P) =
          (∫ ω in A, S ω t x ∂P) + P.real A * heatFlow tent t x := by
    let E (r x : ℝ) := ∫ ω in A, U₀ ω r x ∂P
    let V (r x : ℝ) := ∫ ω in A, S₀ ω r x ∂P
    let D (r x : ℝ) := P.real A * heatFlow tent (a r) x
    let v (r x : ℝ) := E r x - V r x - D r x
    have hvC : Continuous (fun p : SpaceTime => v p.1 p.2) :=
      ((hUmean A).sub (hSMean A hA)).sub (continuous_const.mul hdC)
    let M_S := (2 + M) * (Real.sqrt H / Real.sqrt Real.pi)
    have hMS : 0 ≤ M_S := by dsimp [M_S]; positivity
    let N := (2 + M) + (1 + M_S) + P.real A
    have hN : 0 ≤ N := by dsimp [N]; linarith [measureReal_nonneg (μ := P) (s := A)]
    have hvB (r x : ℝ) : |v r x| ≤ N := by
      have hE : |E r x| ≤ 2 + M := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm (fun ω => U₀ ω r x)).trans
          ((setIntegral_le_integral (hU₁ r x).1.norm (ae_of_all _ fun _ => norm_nonneg _)).trans
            (by simpa only [Real.norm_eq_abs, ← add_assoc, one_add_one_eq_two] using (hU₁ r x).2))
      have hV : |V r x| ≤ 1 + M_S := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm (fun ω => S₀ ω r x)).trans
          ((setIntegral_le_integral (hS₁ r x).1.norm (ae_of_all _ fun _ => norm_nonneg _)).trans
            (by simpa only [Real.norm_eq_abs] using (hS₁ r x).2))
      have hD : |D r x| ≤ P.real A := by
        change |P.real A * heatFlow tent (a r) x| ≤ P.real A
        rw [abs_mul, abs_of_nonneg measureReal_nonneg]
        exact (mul_le_mul_of_nonneg_left (abs_heatFlow_le continuous_tent.measurable hfB _ _) measureReal_nonneg).trans_eq (mul_one _)
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hE hV)) hD)
    have hv₀ (x : ℝ) : v 0 x = 0 := by
      have h0 : a 0 = 0 := haEq 0 ⟨le_rfl, H.coe_nonneg⟩
      have hE : E 0 x = P.real A * tent x := by
        change (∫ ω in A, U ω (a 0) x ∂P) = _
        rw [h0, integral_congr_ae ((hInitΩ x).filter_mono (ae_mono Measure.restrict_le_self))]
        simp [smul_eq_mul]
      have hV : V 0 x = 0 := by
        change (∫ ω in A, S ω (a 0) x ∂P) = 0
        rw [h0]
        simp [hS₀ _ _ _ le_rfl]
      simp [v, hE, hV, D, h0, heatFlow]
    suffices hVan : ∀ t ∈ Icc 0 (H : ℝ), ∀ x, v t x = 0 by
      intro t ht x
      have hh := hVan t ht x
      change (∫ ω in A, U ω (a t) x ∂P) - (∫ ω in A, S ω (a t) x ∂P) -
        P.real A * heatFlow tent (a t) x = 0 at hh
      rw [haEq t ht] at hh
      linarith
    apply bounded_weakHeat_eq_zero v H.coe_nonneg hN hvC hvB hv₀
    intro t ht φ hφ hφc
    by_cases ht₀ : t = 0
    · subst t
      simp [hv₀]
    have htP : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
    obtain ⟨hψ, hψc, hφI, hφ₂, hψI, R, B, D₀, E₀, hR, hφs, hψs, hB, hD, hE⟩ :=
      exists_compactSmoothTest_bounds hφ hφc
    let ψ := deriv (deriv φ)
    let J := PredictableL2.ofDirectSpatialTest φ hφ.continuous.measurable hφ₂ t c hc hci hcb
    let n := t.toNNReal
    obtain ⟨G, hG, hWeak⟩ := hEq j n φ hφ hφc
    have hn : (n : ℝ) = t := Real.coe_toNNReal t ht.1
    have hGJ : W.walshIntegral.integral G = W.walshIntegral.integral J := by
      simpa only [one_smul, zero_smul, add_zero] using
        W.walshIntegral.linear 1 0 J J G (by
          filter_upwards [ae_noiseProduct_time_ne P t] with z hz
          rw [hG, hn]
          change _ = 1 * ((if 0 < z.2.1 ∧ z.2.1 < t then φ z.2.2 else 0) * c z) +
            0 * ((if 0 < z.2.1 ∧ z.2.1 < t then φ z.2.2 else 0) * c z)
          by_cases hh : z.2.1 ∈ Ioc 0 t
          · have hp := hh.2.lt_of_ne hz
            simp [hh, hh.1, hp, hcEq, show z.2.1 ∈ Ioc 0 (H : ℝ) from ⟨hh.1, hh.2.trans ht.2⟩]
          · have hneg : ¬(0 < z.2.1 ∧ z.2.1 < t) := fun h => hh ⟨h.1, h.2.le⟩
            simp [hh, hneg])
    have hUtest : ∀ᵐ ω ∂P, (∫ x, φ x * U₀ ω t x) =
        (∫ x, φ x * tent x) + (W.walshIntegral.integral J) ω +
          (1 / 2 : ℝ) * ∫ r in 0..t, ∫ x, ψ x * U₀ ω r x := by
      filter_upwards [hWeak] with ω hω
      change testedPathDrift φ ψ (∫ x, φ x * tent x) n (temperedJointField j ω) =
        W.walshIntegral.integral G ω at hω
      rw [hn, hGJ, testedPathDrift, testedPathTimeIntegral_eq_intervalIntegral id ψ ht.1] at hω
      have he : (∫ r in 0..t, testedPathPairing id ψ (temperedJointField j ω) r) =
          ∫ r in 0..t, ∫ x, ψ x * U₀ ω r x := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le ht.1] at hr
        simp only [testedPathPairing, id_eq, U₀, haEq r ⟨hr.1, hr.2.trans ht.2⟩]
        rfl
      rw [show (∫ x, φ x * U₀ ω t x) = testedPathPairing id φ (temperedJointField j ω) t from by
        simp only [U₀, haEq t ht, testedPathPairing, id_eq]
        rfl, ← he]
      linarith [hω]
    have hStest : ∀ᵐ ω ∂P, (∫ x, φ x * S₀ ω t x) =
        (W.walshIntegral.integral J) ω + (1 / 2 : ℝ) * ∫ r in 0..t, ∫ x, ψ x * S₀ ω r x := by
      have h := W.testedField_weak_heat hφ hφI hφ₂ hψI hB hD hE htP c hc (by linarith : 0 ≤ 2 + M)
        hci hcb g (fun _ _ => rfl) hS (fun r hr x => by
          have hV : (fun ω : Ω => S ω (r.toNNReal : ℝ) x) =ᵐ[P]
              (W.walshIntegral.integral (g (r.toNNReal, x)) : Ω → ℝ) := hSVersion (r.toNNReal, x)
          exact hV.symm.trans (EventuallyEq.of_eq (funext fun _ =>
            congrArg (fun r => S _ r x) (Real.coe_toNNReal r hr.1.le))))
      filter_upwards [h] with ω hω
      have he : (∫ r in 0..t, ∫ x, ψ x * S ω r x) =
          ∫ r in 0..t, ∫ x, ψ x * S₀ ω r x := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le ht.1] at hr
        simp only [S₀, haEq r ⟨hr.1, hr.2.trans ht.2⟩]
      change (∫ x, φ x * S ω t x) =
        W.walshIntegral.integral J ω + (1 / 2 : ℝ) * ∫ r in 0..t, ∫ x, ψ x * S ω r x at hω
      rw [he] at hω
      simpa only [S₀, haEq t ht] using hω
    have proj (u : Field Ω)
        (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
        {B₁ : ℝ} (hi : ∀ r x, Integrable (fun ω => u ω r x) P)
        (hb : ∀ r x, (∫ ω, |u ω r x| ∂P) ≤ B₁) {d : ℝ}
        (he : ∀ᵐ ω ∂P, (∫ x, φ x * u ω t x) =
          d + W.walshIntegral.integral J ω + (1 / 2 : ℝ) * ∫ r in 0..t, ∫ x, ψ x * u ω r x) :
        (∫ x, φ x * (∫ ω in A, u ω t x ∂P)) =
          P.real A * d + (∫ ω in A, W.walshIntegral.integral J ω ∂P) +
            (1 / 2 : ℝ) * ∫ r in 0..t, ∫ x, ψ x * (∫ ω in A, u ω r x ∂P) := by
      have hsp := setIntegral_weighted_field_comm (fun z : Ω × ℝ => u z.1 t z.2)
        (hu.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
        φ hφ.continuous.measurable hφI (hi t) (hb t) A
      have htm := setIntegral_testedField_time_comm u hu ψ hψ.measurable hψI ht.1 hi hb A
      have hJ : IntegrableOn (W.walshIntegral.integral J : Ω → ℝ) A P :=
        ((Lp.memLp _).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrableOn
      have hiD : IntegrableOn (fun ω : Ω => d + W.walshIntegral.integral J ω) A P :=
        (integrable_const d).add hJ
      have hiT : IntegrableOn (fun ω : Ω => (1 / 2 : ℝ) * ∫ r in 0..t, ∫ x, ψ x * u ω r x) A P :=
        htm.1.integrableOn.const_mul _
      rw [← hsp, integral_congr_ae (he.filter_mono (ae_mono Measure.restrict_le_self)),
        integral_add hiD hiT, integral_add (integrable_const d) hJ, integral_const_mul, htm.2]
      simp [smul_eq_mul]
      rfl
    have hEproj := proj U₀ hU₀ (fun r x => (hU₁ r x).1) (fun r x => (hU₁ r x).2) hUtest
    have hVproj := proj S₀ hS₀joint (fun r x => (hS₁ r x).1) (fun r x => (hS₁ r x).2)
      (d := 0) (hStest.mono fun _ h => by simpa only [zero_add] using h)
    have hDproj := testedFreeHeat_eq_initial_add_generator continuous_tent.measurable hfI hφ hB hD hE ht.1
    -- All three spatial pairings and their time integrals are absolutely integrable.
    have hEbd (r x : ℝ) : |E r x| ≤ 2 + M := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_le_integral (hU₁ r x).1.norm (ae_of_all _ fun _ => norm_nonneg _)).trans
          (by simpa only [Real.norm_eq_abs, ← add_assoc, one_add_one_eq_two] using (hU₁ r x).2))
    have hVbd (r x : ℝ) : |V r x| ≤ 1 + M_S := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_le_integral (hS₁ r x).1.norm (ae_of_all _ fun _ => norm_nonneg _)).trans
          (by simpa only [Real.norm_eq_abs] using (hS₁ r x).2))
    have hDbd (r x : ℝ) : |D r x| ≤ P.real A := by
      rw [abs_mul, abs_of_nonneg measureReal_nonneg]
      exact (mul_le_mul_of_nonneg_left (abs_heatFlow_le continuous_tent.measurable hfB _ _) measureReal_nonneg).trans_eq (mul_one _)
    have hEE := hUmean A
    have hVV := hSMean A hA
    have hDD : Continuous (fun p : SpaceTime => D p.1 p.2) := continuous_const.mul hdC
    have pair (U : ℝ → ℝ → ℝ) (hU : Continuous (fun p : SpaceTime => U p.1 p.2))
        {L : ℝ} (hL : ∀ r x, |U r x| ≤ L)
        (θ : ℝ → ℝ) (hθ : Measurable θ) (hθI : Integrable θ) (r : ℝ) :
        Integrable (fun x => θ x * U r x) := by
      have hm : Measurable (U r) := (hU.comp (continuous_const.prodMk continuous_id)).measurable
      exact (hθI.abs.mul_const L).mono' (hθ.mul hm).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hL r x) (abs_nonneg _))
    have timePair (U : ℝ → ℝ → ℝ) (hU : Continuous (fun p : SpaceTime => U p.1 p.2))
        {L : ℝ} (hL : ∀ r x, |U r x| ≤ L) :
        IntervalIntegrable (fun r => ∫ x, ψ x * U r x) volume 0 t := by
      have hC : Continuous (fun r => ∫ x, ψ x * U r x) := by
        rw [continuous_iff_continuousAt]
        intro r
        apply tendsto_integral_filter_of_dominated_convergence (fun x => |ψ x| * L)
        · exact Eventually.of_forall fun a => (hψ.measurable.mul
            (hU.comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
        · exact Eventually.of_forall fun a => ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hL a x) (abs_nonneg _)
        · exact hψI.abs.mul_const L
        · exact ae_of_all _ fun x => ((continuous_const.mul
            (hU.comp (continuous_id.prodMk continuous_const))) : Continuous (fun a => ψ x * U a x)).continuousAt
      exact hC.intervalIntegrable _ _
    have hDt :
        (∫ x, φ x * D t x) = P.real A * (∫ x, φ x * tent x) +
          (1 / 2 : ℝ) * ∫ r in 0..t, ∫ x, ψ x * D r x := by
      have he₁ : (fun x => φ x * D t x) = fun x => P.real A * (φ x * heatFlow tent t x) := by
        funext x
        simp only [D, haEq t ht]
        ring
      have he₂ : (∫ r in 0..t, ∫ x, ψ x * D r x) =
          P.real A * ∫ r in 0..t, ∫ x, ψ x * heatFlow tent r x := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le ht.1] at hr
        change (∫ x, ψ x * D r x) = P.real A * ∫ x, ψ x * heatFlow tent r x
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by simp only [D, haEq r ⟨hr.1, hr.2.trans ht.2⟩]; ring
      rw [he₁, integral_const_mul, hDproj, he₂]
      ring
    have hpair (θ : ℝ → ℝ) (hθ : Measurable θ) (hθI : Integrable θ) (r : ℝ) :
        (∫ x, θ x * v r x) = (∫ x, θ x * E r x) - (∫ x, θ x * V r x) - ∫ x, θ x * D r x := by
      simp only [v, mul_sub]
      have hEV : Integrable (fun x => θ x * E r x - θ x * V r x) :=
        (pair E hEE hEbd θ hθ hθI r).sub (pair V hVV hVbd θ hθ hθI r)
      rw [integral_sub hEV (pair D hDD hDbd θ hθ hθI r),
        integral_sub (pair E hEE hEbd θ hθ hθI r) (pair V hVV hVbd θ hθ hθI r)]
    have hTV :
        (∫ r in 0..t, ∫ x, ψ x * v r x) =
          ∫ r in 0..t, (∫ x, ψ x * E r x) - (∫ x, ψ x * V r x) - ∫ x, ψ x * D r x := by
      exact intervalIntegral.integral_congr (fun r _ => hpair ψ hψ.measurable hψI r)
    have hTEV : IntervalIntegrable (fun r => (∫ x, ψ x * E r x) - ∫ x, ψ x * V r x) volume 0 t :=
      (timePair E hEE hEbd).sub (timePair V hVV hVbd)
    change (∫ x, φ x * v t x) = (1 / 2 : ℝ) * ∫ r in 0..t, ∫ x, ψ x * v r x
    rw [hpair φ hφ.continuous.measurable hφI t, hTV,
      intervalIntegral.integral_sub hTEV (timePair D hDD hDbd),
      intervalIntegral.integral_sub (timePair E hEE hEbd) (timePair V hVV hVbd)]
    rw [show (∫ x, φ x * E t x) = _ from hEproj, show (∫ x, φ x * V t x) = _ from hVproj, hDt]
    simp only [mul_zero, zero_add, E, V]
    ring
  intro t ht x
  have ht₀ : t ∈ Icc 0 (H : ℝ) := ⟨ht.1.le, ht.2⟩
  let G := g (t.toNNReal, x)
  refine ⟨G, ?_, ?_⟩
  · funext z
    change convolutionKernel t.toNNReal x z.2 * c z = convolutionIntegrand U t x z
    rw [Real.coe_toNNReal t ht.1.le]
    by_cases hp : 0 < z.2.1 ∧ z.2.1 < t
    · simp [convolutionKernel, convolutionIntegrand, hp, hcEq,
        show z.2.1 ∈ Ioc 0 (H : ℝ) from ⟨hp.1, hp.2.le.trans ht.2⟩, U]
    · simp [convolutionKernel, convolutionIntegrand, hp]
  · have hUS : (fun ω : Ω => U ω t x) =ᵐ[P] fun ω => heatFlow tent t x + S ω t x := by
      apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        (fun _ _ _ => (by simpa only [U₀, haEq t ht₀] using (hU₁ t x).1 : Integrable (fun ω => U ω t x) P).integrableOn)
        (fun _ _ _ => ((integrable_const (heatFlow tent t x)).add
          (by simpa only [S₀, haEq t ht₀] using (hS₁ t x).1 : Integrable (fun ω => S ω t x) P)).integrableOn)
      intro A hA _
      change (∫ ω in A, U ω t x ∂P) = ∫ ω in A, (heatFlow tent t x + S ω t x) ∂P
      have hi : IntegrableOn (fun ω : Ω => S ω t x) A P := by
        simpa only [S₀, haEq t ht₀] using (hS₁ t x).1.integrableOn
      rw [hAeq A hA t ht₀ x, integral_add (integrable_const _) hi]
      simp [smul_eq_mul, add_comm]
      rfl
    have hSx : (fun ω : Ω => S ω t x) =ᵐ[P] (W.walshIntegral.integral G : Ω → ℝ) := by
      have he : (fun ω : Ω => S ω (t.toNNReal : ℝ) x) =ᵐ[P]
          (W.walshIntegral.integral G : Ω → ℝ) := hSVersion (t.toNNReal, x)
      have heq : (fun ω : Ω => S ω t x) =ᵐ[P] fun ω => S ω (t.toNNReal : ℝ) x :=
        ae_of_all _ fun ω => congrArg (fun r => S ω r x) (Real.coe_toNNReal t ht.1.le).symm
      exact heq.trans he
    filter_upwards [hUS, hSx] with ω hω hs
    rw [hω, hs]

end SBM
