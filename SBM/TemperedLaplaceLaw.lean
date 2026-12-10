import SBM.TemperedAbsorptionBackwardPair
import SBM.BackwardBoundedExponential

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ContDiff
open SBM.SelectionBackwardLocalization

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- The exact one-time log-Laplace law for the actual tent limit,
with the bounded nonnegative backward absorption solution. -/
theorem HasTentPointwiseMildEquations.tentLimit_laplace_of_backward_absorption
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {f : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {T M C : ℝ} (h : BackwardAbsorptionLogLaplaceTest f G T M)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hEnv : ∀ t ∈ Icc 0 T, ∀ x, G (t, x) ≤ C * Real.exp (-|x|)) :
    (∫ q : TemperedLimitSample μ, Real.exp (-(∫ x, f x * tentLimitField μ j q T x)) ∂μ.completion) =
      Real.exp (-(∫ x, G (0, x) * tent x)) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  obtain ⟨p, hPos, hEnd, h₀, _, K, hK, hInitLevel⟩ :=
    hMild.exists_absorption_backwardPair j hInit hNonneg h hT hC hEnv
  have hB : ∀ᵐ q ∂μ.completion, ∀ t ∈ Icc 0 T, |Real.exp (-p.X t q) * p.Y t q| ≤ 1 := by
    exact ae_of_all _ fun q t _ => by
      rw [(hPos t q).2, mul_one, abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hPos t q).1)
  have hi : ∀ᵐ q ∂μ.completion, q ∈ p.initialLevel K := hInitLevel
  have he := p.terminal_signed_product_eq_of_bounded hT hK zero_le_one hi hB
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
  have hRight :
      (fun q : TemperedLimitSample μ => Real.exp (-p.X 0 q) * p.Y 0 q) =ᵐ[μ.completion]
        fun _ => Real.exp (-(∫ x, G (0, x) * tent x)) :=
    h₀.mono fun q he => by
      change p.X 0 q = ∫ x, G (0, x) * tent x at he
      change Real.exp (-p.X 0 q) * p.Y 0 q = Real.exp (-(∫ x, G (0, x) * tent x))
      rw [he, (hPos 0 q).2, mul_one]
  exact (integral_congr_ae hLeft).symm.trans (he.trans
    ((integral_congr_ae hRight).trans (by simp)))

/-- Smooth nonnegative compactly supported tests have their
one-time Laplace transform determined by the deterministic
absorption equation. -/
theorem HasTentPointwiseMildEquations.exists_tentLimit_laplace
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    (hf₀ : ∀ x, 0 ≤ f x) {T : ℝ} (hT : 0 ≤ T) :
    ∃ G M, BackwardAbsorptionLogLaplaceTest f G T M ∧
      (∫ q, Real.exp (-(∫ x, f x * (temperedJointField j q).testedValue T x)) ∂μ) =
        Real.exp (-(∫ x, G (0, x) * tent x)) := by
  obtain ⟨G, M, C, hC, h, hEnv⟩ :=
    exists_smoothBackwardLogLaplaceTest_with_exp_envelope hf hcompact hf₀ hT
  have hRaw (q : TemperedJointLawSpace) :
      Real.exp (-(∫ x, f x * (temperedJointField j q).testedValue T x)) =
      Real.exp (-(testedPathPairing id f (temperedJointField j q) T)) := rfl
  let U (q : TemperedJointLawSpace) := Real.exp (-(testedPathPairing id f (temperedJointField j q) T))
  have hU : Continuous U := (Real.continuous_exp.comp
    ((continuous_testedPathPairing continuous_id hf.continuous hcompact).comp
      ((continuous_temperedJointField j).prodMk continuous_const)).neg)
  have hid := measurePreserving_temperedLimitSample μ
  have hmap := integral_map (μ := μ.completion) hid.measurable.aemeasurable hU.aestronglyMeasurable
  rw [hid.map_eq] at hmap
  change (∫ q, U q ∂μ) = (∫ q : TemperedLimitSample μ, U q ∂μ.completion) at hmap
  refine ⟨G, M, h, (integral_congr_ae (ae_of_all _ hRaw)).trans (hmap.trans ?_)⟩
  have he : (fun q : TemperedLimitSample μ => U q) =ᵐ[μ.completion]
      fun q => Real.exp (-(∫ x, f x * tentLimitField μ j q T x)) := by
    filter_upwards [ae_tentLimitField_eq μ j hInit] with q hq
    unfold U testedPathPairing
    simp_rw [id_eq, hq T hT]
  exact (integral_congr_ae he).trans
    (hMild.tentLimit_laplace_of_backward_absorption j hInit hNonneg h hT hC hEnv)

end SBM
