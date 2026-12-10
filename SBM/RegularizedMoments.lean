import SBM.RegularizedGlobal

open MeasureTheory Set

namespace SBM

theorem regularizedCoeff_sq_le_abs {η : ℝ} (hη : 0 ≤ η) (a : ℝ) :
    regularizedCoeff η a ^ 2 ≤ |a| := by
  by_cases ha : 0 ≤ a
  · simpa only [abs_of_nonneg ha] using regularizedCoeff_sq_le hη ha
  · simp [regularizedCoeff, max_eq_right (le_of_not_ge ha)]

private theorem integral_abs_le_sqrt_integral_sq {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (hi : Integrable (fun ω => f ω ^ 2) P) :
    (∫ ω, |f ω| ∂P) ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have hLp := (memLp_two_iff_integrable_sq hf).mpr hi
  have hI := (hLp.integrable (by norm_num)).abs
  let a := ∫ ω, |f ω| ∂P
  have ha : 0 ≤ a := integral_nonneg fun _ => abs_nonneg _
  have heq : (∫ ω, (|f ω| - a) ^ 2 ∂P) = (∫ ω, f ω ^ 2 ∂P) - a ^ 2 := by
    have hpoint (ω : Ω) : (|f ω| - a) ^ 2 = (f ω ^ 2 - 2 * a * |f ω|) + a ^ 2 := by
      rw [sub_sq, sq_abs]
      ring
    simp_rw [hpoint]
    have hsub : Integrable (fun ω => f ω ^ 2 - 2 * a * |f ω|) P :=
      hi.sub (hI.const_mul (2 * a))
    rw [integral_add hsub (integrable_const _),
      integral_sub hi (hI.const_mul (2 * a)), integral_const_mul, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    change (∫ ω, f ω ^ 2 ∂P) - 2 * a * a + a ^ 2 = _
    ring
  have hnonneg : 0 ≤ ∫ ω, (|f ω| - a) ^ 2 ∂P := integral_nonneg (fun _ => sq_nonneg _)
  rw [heq] at hnonneg
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp hnonneg)

theorem WhiteNoise.integral_walshIntegral_eq_zero {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (g : PredictableL2 F) :
    ∫ ω, W.walshIntegral.integral g ω ∂P = 0 := by
  rw [← integral_condExp (F.filtration.le 0)]
  exact W.integral_walshProcess_eq_zero g 0

private theorem WhiteNoise.integral_sq_const_add_walshIntegral {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (g : PredictableL2 F) (a : ℝ) :
    (∫ ω, (a + W.walshIntegral.integral g ω) ^ 2 ∂P) =
      a ^ 2 + ∫ z, g.val z ^ 2 ∂noiseProductMeasure P := by
  let I := W.walshIntegral.integral g
  have hi := (Lp.memLp I).integrable (by norm_num)
  have hsq := (Lp.memLp I).integrable_sq
  have heq (ω : Ω) : (a + I ω) ^ 2 = a ^ 2 + (2 * a * I ω + I ω ^ 2) := by ring
  change (∫ ω, (a + I ω) ^ 2 ∂P) = _
  simp_rw [heq]
  have hadd : Integrable (fun ω => 2 * a * I ω + I ω ^ 2) P :=
    (hi.const_mul (2 * a)).add hsq
  rw [integral_add (integrable_const _) hadd,
    integral_add (hi.const_mul (2 * a)) hsq, integral_const_mul, integral_const]
  change (P.real univ) • a ^ 2 + (2 * a * (∫ ω, W.walshIntegral.integral g ω ∂P) +
    ∫ ω, W.walshIntegral.integral g ω ^ 2 ∂P) = _
  rw [W.integral_walshIntegral_eq_zero, W.integral_sq_walshIntegral]
  simp [measureReal_def]

/-- Every regularized tent solution with locally bounded second moments
satisfies a common second-moment bound independent of the coefficient
regularization. -/
theorem WhiteNoise.integral_sq_regularized_tent_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
    (W : WhiteNoise F) {η : ℝ} (hη : 0 ≤ η) (u : Field Ω)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hzero : ∀ ω x, u ω 0 x = tent x)
    {B : ℝ} (hB : 0 ≤ B) {M : ℝ}
    (hM : ∀ p : SpaceTime, p.1 ∈ Icc 0 B →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hsol : ∀ t ∈ Ioc 0 B, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω) :
    ∀ t ∈ Icc 0 B, ∀ x,
      (∫ ω, u ω t x ^ 2 ∂P) ≤ (1 + Real.sqrt B / Real.sqrt Real.pi) ^ 2 := by
  let j (p : SpaceTime) := ∫ ω, u ω p.1 p.2 ^ 2 ∂P
  let E := j '' {p : SpaceTime | p.1 ∈ Icc 0 B}
  let H := sSup E
  have hEb : BddAbove E := ⟨M, fun _ ⟨p, hp, he⟩ => he ▸ (hM p hp).2⟩
  have hEne : E.Nonempty := ⟨j (0, 0), (0, 0), ⟨le_rfl, hB⟩, rfl⟩
  have hj (p : SpaceTime) (hp : p.1 ∈ Icc 0 B) : j p ≤ H := le_csSup hEb ⟨p, hp, rfl⟩
  have hH : 0 ≤ H := (integral_nonneg (fun _ => sq_nonneg _)).trans (hj (0, 0) ⟨le_rfl, hB⟩)
  let D (z : Ω × SpaceTime) :=
    if z.2.1 ∈ Ioc 0 B then regularizedCoeff η (u z.1 z.2.1 z.2.2) ^ 2 else 0
  have hDm : Measurable D := by
    have hm : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) :=
      hu.mono F.predictable_le le_rfl
    have hcoef : Measurable (fun z : Ω × SpaceTime =>
        regularizedCoeff η (u z.1 z.2.1 z.2.2)) := by
      unfold regularizedCoeff
      exact (Real.continuous_sqrt.measurable.comp ((hm.max measurable_const).add_const η)).sub_const _
    exact Measurable.ite ((measurable_fst.comp measurable_snd) measurableSet_Ioc)
      (hcoef.pow_const 2) measurable_const
  have hDn (z : Ω × SpaceTime) : 0 ≤ D z := by unfold D; split <;> positivity
  have hDb (p : SpaceTime) : Integrable (fun ω => D (ω, p)) P ∧
      (∫ ω, D (ω, p) ∂P) ≤ Real.sqrt H := by
    by_cases hp : p.1 ∈ Ioc 0 B
    · have humeas : AEStronglyMeasurable (fun ω => u ω p.1 p.2) P :=
        ((hu.mono F.predictable_le le_rfl).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      have hi := (hM p ⟨hp.1.le, hp.2⟩).1
      have hL := (memLp_two_iff_integrable_sq humeas).mpr hi
      have habs := (hL.integrable (by norm_num)).abs
      have hle (ω : Ω) : D (ω, p) ≤ |u ω p.1 p.2| := by
        simpa only [D, if_pos hp] using regularizedCoeff_sq_le_abs hη (u ω p.1 p.2)
      have hDi : Integrable (fun ω => D (ω, p)) P :=
        habs.mono' ((hDm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
          (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hDn (ω, p))]; exact hle ω)
      refine ⟨hDi, ?_⟩
      exact (integral_mono hDi habs hle).trans
        ((integral_abs_le_sqrt_integral_sq humeas hi).trans
          (Real.sqrt_le_sqrt (hj p ⟨hp.1.le, hp.2⟩)))
    · simp only [D, if_neg hp, integral_zero]
      exact ⟨integrable_zero Ω ℝ P, Real.sqrt_nonneg H⟩
  let c : ℝ := Real.sqrt B / Real.sqrt Real.pi
  have hc : 0 ≤ c := by positivity
  have hself : H ≤ 1 + Real.sqrt H * c := by
    apply csSup_le hEne
    rintro _ ⟨p, hp, rfl⟩
    by_cases ht : 0 < p.1
    · obtain ⟨g, hg, hEq⟩ := hsol p.1 ⟨ht, hp.2⟩ p.2
      have hDr : (fun z => g.val z ^ 2) =
          fun z => convolutionKernel p.1 p.2 z.2 ^ 2 * D z := by
        funext z
        rw [hg, regularizedConvolutionIntegrand, mul_pow]
        by_cases hs : 0 < z.2.1 ∧ z.2.1 < p.1
        · have hsp : z.2.1 ∈ Ioc 0 B := ⟨hs.1, hs.2.le.trans hp.2⟩
          simp only [D, if_pos hsp]
        · simp [convolutionKernel, hs]
      have henergy := (integral_convolutionEnergy_le ht.le p.2 D hDm hDn
        (fun r => (hDb r).1) (fun r => (hDb r).2)).2
      have hfree := (heatFlow_tent_bounds ht p.2)
      calc
        _ = heatFlow tent p.1 p.2 ^ 2 + ∫ z, g.val z ^ 2 ∂noiseProductMeasure P := by
          unfold j
          rw [← W.integral_sq_const_add_walshIntegral g]
          apply integral_congr_ae
          filter_upwards [hEq] with ω hω
          rw [hω]
        _ ≤ _ := by
          rw [hDr]
          apply add_le_add (show heatFlow tent p.1 p.2 ^ 2 ≤ 1 by nlinarith [hfree.1, hfree.2])
          exact henergy.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hp.2) (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _))
    · have hp₀ : p.1 = 0 := le_antisymm (le_of_not_gt ht) hp.1
      have htent : j p = (tent p.2) ^ 2 := by
        simp [j, hp₀, hzero, integral_const, measureReal_def]
      rw [htent]
      have h : 0 ≤ Real.sqrt H * c := mul_nonneg (Real.sqrt_nonneg _) hc
      nlinarith [tent_nonneg p.2, tent_le_one p.2]
  have hroot : Real.sqrt H ≤ 1 + c := by
    by_contra! hbad
    have hpos : 0 < (Real.sqrt H - (1 + c)) * (Real.sqrt H + 1) :=
      mul_pos (sub_pos.mpr hbad) (by positivity)
    nlinarith [Real.sq_sqrt hH]
  intro t ht x
  refine (hj (t, x) ht).trans ?_
  change H ≤ (1 + c) ^ 2
  rw [← Real.sq_sqrt hH]
  have hnonneg : 0 ≤ 1 + c := by positivity
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (Real.sqrt_nonneg H), abs_of_nonneg hnonneg]
  exact hroot

end SBM
