import SBM.PhysicalSignedBackwardTests
import SBM.TemperedSignedBackwardPair
import SBM.SelectionSignedScreenBackwardBridge

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open SBM.SelectionSignedScreenBackwardBridge SBM.SelectionBackwardLocalization
open SBM.SelectionPhysicalScreenPerturbation SBM.SelectionFiniteKernelComparison

namespace SBM

local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

set_option maxHeartbeats 1600000 in
/-- The signed terminal exponential inequality on the actual tent
solution, with initial pairings given by the physical backward tests. -/
theorem HasTentPointwiseMildEquations.tentLimit_signed_screen_moment
    {μ : Measure TemperedJointLawSpace} [IsProbabilityMeasure μ]
    {W : WhiteNoise (temperedLimitBasis μ)} (hMild : HasTentPointwiseMildEquations μ W)
    (j : Fin 2)
    (hInit : ∀ᵐ q ∂μ, ∀ x, (temperedJointField j q).testedValue 0 x = tent x)
    (hNonneg : ∀ᵐ q : TemperedLimitSample μ ∂μ.completion,
      ∀ (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ (temperedJointField j q).testedValue t x)
    {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (L : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A b B m t : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 ≤ B)
    (hm : 0 ≤ m) (ht : 0 < t)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Continuous G) (hG₀ : ∀ y, 0 ≤ G y)
    (hGb : ∀ y, G y ≤ B * Real.exp (-b * (y - c)^2)) :
    let R (ω : TemperedLimitSample μ) :=
      m * tentLimitField μ j ω t c *
        Real.exp (-(q * tentLimitField μ j ω t c - ∫ y, (tilt * G y) * tentLimitField μ j ω t y))
    let C := Real.exp (-(∫ y, tent y * (V - H) (t, y))) *
      ∫ y, tent y * finitePointSourceKilledHeatKernel (V - H) 0 t c y
    Integrable R μ.completion ∧ (∫⁻ ω, ENNReal.ofReal (R ω) ∂μ.completion) ≤
      ENNReal.ofReal (m * C) := by
  letI : IsProbabilityMeasure μ.completion := ⟨show μ (univ : Set TemperedJointLawSpace) = 1 from measure_univ⟩
  let Ω := TemperedLimitSample μ
  let ε (n : ℕ) := t * (1 / ((n : ℝ) + 1))
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεt (n : ℕ) : ε n ≤ t := by
    refine mul_le_of_le_one_right ht.le (div_le_one (by positivity) |>.mpr ?_)
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hε₀ : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
  let v (p : ℝ × ℝ) := (V - H) (t - p.1, p.2)
  let d (p : ℝ × ℝ) := kernelOn (V - H) 0 (t - p.1) c p.2
  have hTests (n : ℕ) := physical_signed_backward_tests L hq ha hζ htilt hA hb hB
    (hε n) (hεt n) hV hH hG.measurable hG₀ hGb
  have hPairs (n : ℕ) :
      ∃ p : BackwardPair μ.completion (clampedTemperedLimitFiltration μ (t - ε n)) (t - ε n),
        (∀ s ω, 0 ≤ p.Y s ω) ∧
        (∀ s ∈ Icc 0 (t - ε n), ∀ᵐ ω ∂μ.completion,
          p.X s ω = (∫ x, v (s, x) * tentLimitField μ j ω s x) ∧
          p.Y s ω = ∫ x, d (s, x) * tentLimitField μ j ω s x) := by
    obtain ⟨C, hC, D, hD, hv, hd, hd₀⟩ := hTests n
    exact hMild.exists_signed_backwardPair j hInit hNonneg (sub_nonneg.mpr (hεt n))
      hC hD hv hd hd₀
  choose p hY hPair using hPairs
  have hPath : ∀ᵐ ω : Ω ∂μ.completion, TemperedPath (tentLimitField μ j ω) ∧
      ∀ s ≥ 0, ∀ x, 0 ≤ tentLimitField μ j ω s x := by
    filter_upwards [ae_tentLimitField_eq μ j hInit, hNonneg] with ω he hn
    refine ⟨?_, fun s hs x => (he s hs x).symm ▸ hn s hs x⟩
    let U := (temperedJointField j ω).testedValue
    have hU : TemperedPath U := (temperedJointField j ω).temperedPath
    refine ⟨fun s hs => (hU.1 s hs).congr (fun x => (he s hs x).symm), ?_, ?_⟩
    · intro s hs κ hκ
      rw [show tentLimitField μ j ω s = U s from funext (he s hs)]
      exact hU.2.1 s hs κ hκ
    · intro s hs κ hκ e he₀
      obtain ⟨δ, hδ, h⟩ := hU.2.2 s hs κ hκ e he₀
      refine ⟨δ, hδ, fun r hr hrs x => ?_⟩
      simpa only [he r hr, he s hs] using h r hr hrs x
  have hdEq (s : ℝ) (hs : 0 < t - s) (x : ℝ) :
      d (s, x) = finitePointSourceKilledHeatKernel (V - H) 0 (t - s) c x :=
    kernelOn_eq le_rfl hs c x
  have hEnd (n : ℕ) :
      ∀ᵐ ω ∂μ.completion,
        (p n).X (t - ε n) ω = (∫ y, (V - H) (ε n, y) * tentLimitField μ j ω (t - ε n) y) ∧
        (p n).Y (t - ε n) ω = ∫ y, finitePointSourceKilledHeatKernel (V - H) 0 (ε n) c y *
          tentLimitField μ j ω (t - ε n) y := by
    have hr : t - ε n ∈ Icc 0 (t - ε n) := ⟨sub_nonneg.mpr (hεt n), le_rfl⟩
    filter_upwards [hPair n _ hr] with ω hω
    have hs : t - (t - ε n) = ε n := by ring
    have hds (x : ℝ) : d (t - ε n, x) = finitePointSourceKilledHeatKernel (V - H) 0 (ε n) c x := by
      rw [hdEq _ (hs.symm ▸ hε n), hs]
    simpa only [v, hs, hds] using hω
  let x₀ := ∫ y, tent y * (V - H) (t, y)
  let y₀ := ∫ y, tent y * finitePointSourceKilledHeatKernel (V - H) 0 t c y
  have hInitial (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (Real.exp (-(p n).X 0 ω) * (p n).Y 0 ω)
      ∂μ.completion) ≤ ENNReal.ofReal (Real.exp (-x₀) * y₀) := by
    apply le_of_eq
    apply initial_product_lintegral_of_pairings
    filter_upwards [hPair n 0 ⟨le_rfl, sub_nonneg.mpr (hεt n)⟩] with ω hω
    have hds (x : ℝ) : d (0, x) = finitePointSourceKilledHeatKernel (V - H) 0 t c x := by
      rw [hdEq _ (by simpa only [sub_zero] using ht), sub_zero]
    simpa only [v, sub_zero, hds, x₀, y₀, tentLimitField, lt_irrefl, if_false, le_refl,
      if_true, mul_comm] using hω
  have hPositive (n : ℕ) : ∀ᵐ ω ∂μ.completion, ∀ s ∈ Icc 0 (t - ε n), 0 ≤ (p n).Y s ω :=
    ae_of_all μ.completion fun ω s _ => hY n s ω
  exact @signed_screen_moment_of_backward_pairs Ω Ξ
    (inferInstanceAs (MeasurableSpace (TemperedLimitSample μ))) _ μ.completion ν
    (inferInstanceAs (IsProbabilityMeasure μ.completion)) (inferInstanceAs (IsProbabilityMeasure ν))
    L q c a ζ tilt A b B m t (Real.exp (-x₀) * y₀) hq ha hζ htilt hA hb hB hm ht.le V H G hV hH
    hG hG₀ hGb ε hε hεt hε₀ (fun n => clampedTemperedLimitFiltration μ (t - ε n))
    p (tentLimitField μ j) hPath hEnd hPositive hInitial

end SBM
