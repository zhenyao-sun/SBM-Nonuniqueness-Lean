import SBM.TemperedLimitInitial
import SBM.TestedFourthMoment
import SBM.WalshTestedHeat

open MeasureTheory Set

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
attribute [local irreducible] TemperedPathSpace.testedValue

/-- Pointwise fourth moments on a slab suffice for the predictable
square-root coefficient cut off at the slab's upper endpoint. -/
theorem exists_temperedLimit_squareRootIntegrands (μ : Measure TemperedJointLawSpace)
    [IsProbabilityMeasure μ] (j : Fin 2) {T : ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (hPoint : ∀ r ∈ Icc 0 T, ∀ x,
      Integrable (fun q => (temperedJointField j q).testedValue r x ^ 4) μ ∧
        (∫ q, (temperedJointField j q).testedValue r x ^ 4 ∂μ) ≤ M) :
    ∃ c : TemperedLimitSample μ × SpaceTime → ℝ,
      Measurable[(temperedLimitBasis μ).predictable] c ∧
      (∀ z, c z = if z.2.1 ∈ Ioc 0 T then Real.sqrt ((temperedJointField j z.1).testedValue z.2.1 z.2.2) else 0) ∧
      (∀ p : SpaceTime, Integrable (fun q => c (q, p) ^ 2) μ.completion) ∧
      ∀ p : SpaceTime, (∫ q, c (q, p) ^ 2 ∂μ.completion) ≤ 2 + M := by
  let Ω := TemperedLimitSample μ
  let m₀ : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (TemperedLimitSample μ))
  let F : @StochasticBasis Ω m₀ μ.completion := temperedLimitBasis μ
  let U (z : Ω × SpaceTime) := if 0 < z.2.1 then (temperedJointField j z.1).testedValue z.2.1 z.2.2 else 0
  have hU : Measurable[F.predictable] U := predictable_temperedJointField μ j
  let e (p : SpaceTime) := (Ioc (0 : ℝ) T).indicator (fun _ => (1 : ℝ)) p.1
  have he : Measurable e := (measurable_const.indicator measurableSet_Ioc).comp measurable_fst
  have hEP (p : SpaceTime) (hp : p.1 ≤ 0) : e p = 0 :=
    indicator_of_notMem (fun h => not_lt_of_ge hp h.1) _
  let c (z : Ω × SpaceTime) := e z.2 * Real.sqrt (U z)
  have hc : Measurable[F.predictable] c :=
    (F.predictable_of_deterministic_weight he hEP).mul (Real.continuous_sqrt.measurable.comp hU)
  have hEq (z : Ω × SpaceTime) : c z = if z.2.1 ∈ Ioc 0 T then
      Real.sqrt ((temperedJointField j z.1).testedValue z.2.1 z.2.2) else 0 := by
    by_cases hz : z.2.1 ∈ Ioc 0 T
    · simp [c, e, U, hz, hz.1]
    · simp [c, e, U, hz]
  have hBound (p : SpaceTime) :
      Integrable (fun q => c (q, p) ^ 2) μ.completion ∧
        (∫ q, c (q, p) ^ 2 ∂μ.completion) ≤ 2 + M := by
    by_cases hp : p.1 ∈ Ioc 0 T
    · let X (q : TemperedJointLawSpace) := (temperedJointField j q).testedValue p.1 p.2
      have hm : Measurable X :=
        (TemperedPathSpace.continuous_testedValue.comp ((continuous_temperedJointField j).prodMk
          (continuous_const.prodMk continuous_const))).measurable
      have h₄ := hPoint p.1 ⟨hp.1.le, hp.2⟩ p.2
      have h₂ := secondMoment_of_fourthMoment hm h₄
      have hDom := (integrable_const (1 : ℝ)).add h₂.1
      have hLe (q : TemperedJointLawSpace) : Real.sqrt (X q) ^ 2 ≤ 1 + X q ^ 2 := by
        rcases le_total (X q) 0 with h | h
        · rw [Real.sqrt_eq_zero_of_nonpos h]
          simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]
          positivity
        · rw [Real.sq_sqrt h]
          nlinarith [sq_nonneg (X q - 1 / 2)]
      have hI : Integrable (fun q => Real.sqrt (X q) ^ 2) μ :=
        hDom.mono' (Real.continuous_sqrt.measurable.comp hm |>.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hLe q)
      have hint : (∫ q, Real.sqrt (X q) ^ 2 ∂μ) ≤ 2 + M := by
        refine (integral_mono hI hDom hLe).trans ?_
        change (∫ q, (1 : ℝ) + X q ^ 2 ∂μ) ≤ 2 + M
        rw [integral_add (integrable_const _) h₂.1]
        have hh : (∫ q : TemperedJointLawSpace, (1 : ℝ) ∂μ) = 1 := by simp
        rw [hh]
        linarith [h₂.2]
      have hMap := measurePreserving_temperedLimitSample μ
      have hPow : (fun q : Ω => c (q, p) ^ 2) = (fun q => Real.sqrt (X q) ^ 2) ∘ (id : Ω → TemperedJointLawSpace) := by
        funext q
        simp only [hEq, hp, if_true, Function.comp_apply, id_eq, X]
      rw [hPow]
      have he := integral_map hMap.measurable.aemeasurable
        (μ := μ.completion) (f := fun q => Real.sqrt (X q) ^ 2)
        (by rw [hMap.map_eq]; exact ((Real.continuous_sqrt.measurable.comp hm).pow_const 2).aestronglyMeasurable)
      rw [hMap.map_eq] at he
      exact ⟨hMap.integrable_comp_of_integrable hI, he.symm.trans_le hint⟩
    · simp only [hEq, hp, if_false, zero_pow (by decide : (2 : ℕ) ≠ 0), integrable_zero,
        integral_zero, true_and]
      linarith
  exact ⟨c, hc, hEq, fun p => (hBound p).1, fun p => (hBound p).2⟩

end SBM
