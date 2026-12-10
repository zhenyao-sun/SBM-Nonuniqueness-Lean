import SBM.TemperedLaplaceLaw
import SBM.BackwardPairShift

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ContDiff
open SBM.SelectionBackwardLocalization

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- The actual tent limit's conditional Laplace transform is the
backward absorption pairing at the conditioning time, in the
completed, right-continuous joint filtration. -/
theorem HasTentPointwiseMildEquations.tentLimit_conditionalLaplace_of_backward_absorption
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {f : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {T M C : ℝ} (h : BackwardAbsorptionLogLaplaceTest f G T M)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hEnv : ∀ t ∈ Icc 0 T, ∀ x, G (t, x) ≤ C * Real.exp (-|x|)) :
    ∀ s ∈ Icc 0 T,
      μ.completion[(fun q => Real.exp (-(∫ x, f x * tentLimitField μ j q T x))) |
        (temperedLimitBasis μ).filtration s] =ᵐ[μ.completion]
          fun q => Real.exp (-(∫ x, G (s, x) * tentLimitField μ j q s x)) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  obtain ⟨p, hPos, hEnd, _, hLp, _⟩ :=
    hMild.exists_absorption_backwardPair j hInit hNonneg h hT hC hEnv
  have hB : ∀ᵐ q ∂μ.completion, ∀ t ∈ Icc 0 T, |Real.exp (-p.X t q) * p.Y t q| ≤ 1 := by
    exact ae_of_all _ fun q t _ => by
      rw [(hPos t q).2, mul_one, abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hPos t q).1)
  have hAtT := (hEnd T ⟨hT, le_rfl⟩).mono fun q hq => by
    change p.X T q = ∫ x, G (T, x) * tentLimitField μ j q T x at hq
    simp_rw [h.terminal] at hq
    exact hq
  have hLeft :
      (fun q : TemperedLimitSample μ => Real.exp (-p.X T q) * p.Y T q) =ᵐ[μ.completion]
        fun q => Real.exp (-(∫ x, f x * tentLimitField μ j q T x)) :=
    hAtT.mono fun q he => by
      change Real.exp (-p.X T q) * p.Y T q = Real.exp (-(∫ x, f x * tentLimitField μ j q T x))
      rw [he, (hPos T q).2, mul_one]
  intro s hs
  have hRight :
      (fun q : TemperedLimitSample μ => Real.exp (-p.X s q) * p.Y s q) =ᵐ[μ.completion]
        fun q => Real.exp (-(∫ x, G (s, x) * tentLimitField μ j q s x)) :=
    (hEnd s hs).mono fun q he => by
      change p.X s q = ∫ x, G (s, x) * tentLimitField μ j q s x at he
      change Real.exp (-p.X s q) * p.Y s q = Real.exp (-(∫ x, G (s, x) * tentLimitField μ j q s x))
      rw [he, (hPos s q).2, mul_one]
  have he := p.condExp_terminal_signed_product_eq hLp hs zero_le_one hB
  have hFiltration : clampedTemperedLimitFiltration μ T s = (temperedLimitBasis μ).filtration s := by
    change (temperedLimitBasis μ).filtration (clampTime T s) = _
    rw [clampTime_eq_self hs]
  rw [hFiltration] at he
  exact (condExp_congr_ae hLeft.symm).trans (he.trans hRight)

/-- The conditional law is available for each smooth nonnegative
compactly supported terminal test and all deterministic earlier times. -/
theorem HasTentPointwiseMildEquations.exists_tentLimit_conditionalLaplace
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (hf₀ : ∀ x, 0 ≤ f x) {T : ℝ} (hT : 0 ≤ T) :
    ∃ G M, BackwardAbsorptionLogLaplaceTest f G T M ∧
      ∀ s ∈ Icc 0 T,
        μ.completion[(fun q => Real.exp (-(∫ x, f x * tentLimitField μ j q T x))) |
          (temperedLimitBasis μ).filtration s] =ᵐ[μ.completion]
            fun q => Real.exp (-(∫ x, G (s, x) * tentLimitField μ j q s x)) := by
  obtain ⟨G, M, C, hC, h, hEnv⟩ :=
    exists_smoothBackwardLogLaplaceTest_with_exp_envelope hf hcompact hf₀ hT
  exact ⟨G, M, h, hMild.tentLimit_conditionalLaplace_of_backward_absorption j hInit hNonneg h hT hC hEnv⟩

end SBM
