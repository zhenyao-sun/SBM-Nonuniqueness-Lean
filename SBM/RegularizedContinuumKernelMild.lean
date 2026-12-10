import SBM.SelectionLatticeKernelMild
import SBM.RegularizedPrescribedForcing

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

open SelectionWalshKernelStability

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The usual prescribed-source regularized mild equation is the
continuum instance of the kernel stability interface. -/
noncomputable def WhiteNoise.continuumKernelMild (W : WhiteNoise F)
    {η T : ℝ} (f : ℝ → ℝ) (b u : Field Ω)
    (h₀ : ∀ x, ∀ᵐ ω ∂P, u ω 0 x = f x)
    (h : ∀ t ∈ Ioc 0 T, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow f t x + W.walshIntegral.integral g ω +
        driftConvolution b ω t x) :
    KernelMild W η u (fun t : Icc (0 : ℝ) T => convolutionKernel t) := by
  classical
  let Z : PredictableL2 F := ⟨0, measurable_const, MemLp.zero⟩
  let G (t : Icc (0 : ℝ) T) (x : ℝ) : PredictableL2 F :=
    if ht : 0 < (t : ℝ) then (h t ⟨ht, t.property.2⟩ x).choose else Z
  have hZ : W.walshIntegral.integral Z = 0 := by
    simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 Z Z Z
      (ae_of_all _ fun _ => by simp [Z])
  have hZero (p : SpaceTime) (x : ℝ) : convolutionKernel 0 x p = 0 := by
    have hn : ¬ (0 < p.1 ∧ p.1 < 0) := fun h => h.1.not_gt h.2
    simp [convolutionKernel, hn]
  refine ⟨(fun _ => heatFlow f), driftConvolution b, G, ?_, ?_⟩
  · intro t x
    by_cases ht : 0 < (t : ℝ)
    · exact ae_of_all _ fun p => by
        simp only [G, dif_pos ht, (h t ⟨ht, t.property.2⟩ x).choose_spec.1, regularizedConvolutionIntegrand]
    · have ht₀ : (t : ℝ) = 0 := le_antisymm (not_lt.mp ht) t.property.1
      exact ae_of_all _ fun p => by simp [G, Z, ht₀, hZero]
  · intro t x
    by_cases ht : 0 < (t : ℝ)
    · filter_upwards [(h t ⟨ht, t.property.2⟩ x).choose_spec.2] with ω hω
      rw [show G t x = (h t ⟨ht, t.property.2⟩ x).choose from dif_pos ht, hω]
      ring
    · have ht₀ : (t : ℝ) = 0 := le_antisymm (not_lt.mp ht) t.property.1
      rw [show G t x = Z from dif_neg ht, hZ]
      filter_upwards [h₀ x, Lp.coeFn_zero ℝ 2 P] with ω hω hz
      simp only [ht₀, hω, Pi.zero_apply, hz, heatFlow, lt_irrefl, if_false, driftConvolution, hZero,
        zero_mul, integral_zero, add_zero]

end SBM
