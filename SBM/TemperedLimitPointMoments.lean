import SBM.TemperedLimitSolution
import SBM.WalshSquareRootMomentBootstrap
import SBM.RegularizedMoments
import SBM.HeatWeightedMomentAdapters

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

/-- At every fixed positive point the nonnegative limit's first moment
is the free heat evolution. The two fields share the same argument. -/
theorem HasTentPointwiseMildEquations.firstMoment
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun q : TemperedLimitSample μ => (temperedJointField j q).testedValue t x) μ.completion ∧
    (∫ q : TemperedLimitSample μ, (temperedJointField j q).testedValue t x ∂μ.completion) =
      heatFlow tent t x := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  obtain ⟨g, _, he⟩ := hMild j t ht x
  have hi := (Lp.memLp (W.walshIntegral.integral g)).integrable (by norm_num)
  refine ⟨((integrable_const _).add hi).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add (integrable_const _) hi,
    W.integral_walshIntegral_eq_zero, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, add_zero]

private theorem tentLimitField_mild_all_nonnegative
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
    ∃ g : PredictableL2 (temperedLimitBasis μ),
      (g.val = fun z => convolutionKernel t x z.2 *
        Real.sqrt (tentLimitField μ j z.1 z.2.1 z.2.2)) ∧
      (fun q => tentLimitField μ j q t x) =ᵐ[μ.completion]
        fun q => heatFlow tent t x + W.walshIntegral.integral g q := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  rcases ht.eq_or_lt with he | hp
  · subst t
    let g : PredictableL2 (temperedLimitBasis μ) := ⟨0, measurable_const, MemLp.zero⟩
    have hI : W.walshIntegral.integral g = 0 := by
      simpa only [zero_smul, add_zero] using
        W.walshIntegral.linear 0 0 g g g (ae_of_all _ fun _ => by simp [g])
    refine ⟨g, ?_, ?_⟩
    · funext z
      have hz : ¬ (0 < z.2.1 ∧ z.2.1 < 0) := fun h => (not_lt_of_ge h.1.le) h.2
      simp [g, convolutionKernel, hz]
    · rw [hI]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ.completion] with q hq
      simp [tentLimitField, heatFlow]
  · obtain ⟨g, hg, hf⟩ := hMild j t hp x
    refine ⟨g, hg.trans ?_, ?_⟩
    · funext z
      simp only [convolutionIntegrand, convolutionKernel]
      split
      · rename_i hz
        simp [tentLimitField, hz.1]
      · simp
    · simpa only [tentLimitField, if_pos hp] using hf

/-- The actual limit's deterministic tent slice and zero-mean Walsh
increments seed the generic square-root moment bootstrap with a
uniform first moment of at most one. -/
theorem HasTentPointwiseMildEquations.exists_uniform_tentLimitField_moment
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {T : ℝ} (_hT : 0 ≤ T) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ x,
      MemLp (fun q => tentLimitField μ j q t x) p μ.completion ∧
      eLpNorm (fun q => tentLimitField μ j q t x) p μ.completion ≤ C := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let U (z : TemperedLimitSample μ × SpaceTime) : ℝ := tentLimitField μ j z.1 z.2.1 z.2.2
  let X (a : Icc (0 : ℝ) T × ℝ) (q : TemperedLimitSample μ) := tentLimitField μ j q a.1 a.2
  let K (a : Icc (0 : ℝ) T × ℝ) := convolutionKernel a.1 a.2
  let d (a : Icc (0 : ℝ) T × ℝ) := heatFlow tent a.1 a.2
  have hFirst : ∀ a, eLpNorm (X a) 1 μ.completion ≤ 1 := by
    intro a
    rcases a.1.property.1.eq_or_lt with he | hpos
    · simp only [X, tentLimitField, ← he, lt_self_iff_false, if_false, le_refl, if_true]
      rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero μ.completion), ← ofReal_norm_eq_enorm,
        Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _), measure_univ, ENNReal.one_rpow, mul_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (tent_le_one _)
    · obtain ⟨hi, heq⟩ := hMild.firstMoment j hpos a.2
      have hnn : 0 ≤ᵐ[μ.completion] fun q : TemperedLimitSample μ =>
          (temperedJointField j q).testedValue a.1 a.2 :=
        hNonneg.mono (fun q hq => hq a.1 a.1.property.1 a.2)
      simp only [X, tentLimitField, if_pos hpos]
      rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi]
      have he' : (∫ q : TemperedLimitSample μ, ‖(temperedJointField j q).testedValue a.1 a.2‖
          ∂μ.completion) = heatFlow tent a.1 a.2 :=
        (integral_congr_ae (hnn.mono fun _ h => Real.norm_of_nonneg h)).trans heq
      rw [he', ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (heatFlow_tent_bounds hpos a.2).2
  have hDet (a : Icc (0 : ℝ) T × ℝ) : ‖d a‖ₑ ≤ 1 := by
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (abs_heatFlow_le continuous_tent.measurable
      (fun x => by rw [abs_of_nonneg (tent_nonneg x)]; exact tent_le_one x) _ _)
  have hEnergy (a : Icc (0 : ℝ) T × ℝ) : (∫⁻ z, ‖K a z‖ₑ ^ (2 : ℕ) ∂intensity) ≤
      ENNReal.ofReal (Real.sqrt T / Real.sqrt Real.pi) := by
    rw [lintegral_sq_enorm_convolutionKernel a.1.property.1 a.2]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt a.1.property.2) (Real.sqrt_nonneg _))
  have hSections (a : Icc (0 : ℝ) T × ℝ) :
      ∀ᵐ z ∂intensity, K a z ≠ 0 →
      (∃ b, (fun q => U (q, z)) =ᵐ[μ.completion] X b) ∨
        (fun q => U (q, z)) =ᵐ[μ.completion] 0 := by
    exact ae_of_all _ fun z hz => by
      have hz' : 0 < z.1 ∧ z.1 < (a.1 : ℝ) := by
        by_contra h
        exact hz (by simp [K, convolutionKernel, h])
      exact Or.inl ⟨(⟨z.1, hz'.1.le, hz'.2.le.trans a.1.property.2⟩, z.2), EventuallyEq.rfl⟩
  obtain ⟨C, hC, hc⟩ := W.exists_uniform_eLpNorm_of_squareRoot_mild X U K d
    ENNReal.one_ne_top ENNReal.ofReal_ne_top hDet hEnergy hSections
    (fun a => tentLimitField_mild_all_nonnegative hMild j a.1.property.1 a.2)
    ⟨1, ENNReal.one_ne_top, hFirst⟩ p hp
  exact ⟨C, hC, fun t ht x => hc (⟨t, ht⟩, x)⟩

/-- The actual unforced stochastic convolutions have the archived
space and time increment rates at every even moment order. -/
theorem HasTentPointwiseMildEquations.exists_uniform_tentLimitField_convolution_increment
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {T : ℝ} (hT : 0 ≤ T) {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y,
      eLpNorm (fun q => (tentLimitField μ j q t x - heatFlow tent t x) -
        (tentLimitField μ j q s y - heatFlow tent s y)) ((2 * m : ℕ) : ℝ≥0∞) μ.completion ^ 2 ≤
          ENNReal.ofReal (C * (|x - y| + Real.sqrt |t - s|)) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let U (z : TemperedLimitSample μ × SpaceTime) : ℝ := tentLimitField μ j z.1 z.2.1 z.2.2
  obtain ⟨A, hA, hU⟩ := hMild.exists_uniform_tentLimitField_moment j hNonneg hT
    (m : ℝ≥0∞) (ENNReal.natCast_ne_top _)
  let D := 8 * (Real.sqrt Real.pi)⁻¹
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hconstant : 0 ≤ gaussianEvenStepConstant m := (by norm_num : (0 : ℝ) ≤ 1).trans
    (one_le_gaussianEvenStepConstant m)
  refine ⟨gaussianEvenStepConstant m * (A.toReal * D), by positivity, ?_⟩
  intro t ht s hs x y
  obtain ⟨g, hg, hgt⟩ := tentLimitField_mild_all_nonnegative hMild j ht.1 x
  obtain ⟨h, hh, hhs⟩ := tentLimitField_mild_all_nonnegative hMild j hs.1 y
  let K := convolutionKernel t x
  let L := convolutionKernel s y
  have hSections : ∀ᵐ z ∂intensity, K z - L z ≠ 0 →
      eLpNorm (fun q => U (q, z)) (m : ℝ≥0∞) μ.completion ≤ A := by
    exact ae_of_all _ fun z hz => by
      have hz' : 0 < z.1 ∧ z.1 ≤ T := by
        by_contra h
        have ht' : ¬ (0 < z.1 ∧ z.1 < t) :=
          fun he => h ⟨he.1, he.2.le.trans ht.2⟩
        have hs' : ¬ (0 < z.1 ∧ z.1 < s) :=
          fun he => h ⟨he.1, he.2.le.trans hs.2⟩
        exact hz (by simp [K, L, convolutionKernel, ht', hs'])
      exact (hU z.1 ⟨hz'.1.le, hz'.2⟩ z.2).2
  have hEnergy : (∫⁻ z, ‖K z - L z‖ₑ ^ (2 : ℕ) ∂intensity) ≤
      ENNReal.ofReal (D * (|x - y| + Real.sqrt |t - s|)) :=
    lintegral_sq_enorm_sub_convolutionKernel_le hs.1 ht.1 x y
  have hb := W.walshIntegral_even_sq_sub_of_squareRoot hm g h K L U hg hh hA hSections
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEnergy)
  have he : (fun q => (tentLimitField μ j q t x - heatFlow tent t x) -
      (tentLimitField μ j q s y - heatFlow tent s y)) =ᵐ[μ.completion]
      (W.walshIntegral.integral g : TemperedLimitSample μ → ℝ) -
      (W.walshIntegral.integral h : TemperedLimitSample μ → ℝ) := by
    filter_upwards [hgt, hhs] with q htq hsq
    change _ = W.walshIntegral.integral g q - W.walshIntegral.integral h q
    rw [htq, hsq]
    ring
  rw [eLpNorm_congr_ae he]
  refine hb.trans ((mul_le_mul_left' (mul_le_mul_left' hEnergy A)
    (ENNReal.ofReal (gaussianEvenStepConstant m))).trans_eq ?_)
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul hconstant]
  congr 1
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  ring

end SBM
