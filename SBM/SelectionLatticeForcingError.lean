import SBM.SelectionLatticeHeatVariation
import SBM.SelectionLatticeMild
import SBM.PredictableDuhamel

open MeasureTheory Set Filter
open scoped Topology

namespace SBM.SelectionLatticeMild

open SBM.SelectionLatticeMildKernel SBM.SelectionLatticeHeatConvergence

variable {Ω : Type}

/-- For a bounded spatially measurable source, evaluated at lattice
sites, the Poisson Duhamel term converges uniformly to the continuous
heat Duhamel term on every fixed observation horizon. -/
theorem exists_sourceFlow_error (T : ℝ) :
    ∃ ε : ℝ → ℝ, (∀ h, 0 ≤ ε h) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ h > 0, ∀ t ∈ Icc 0 T, ∀ i : ℤ, ∀ b : Field Ω, ∀ ω : Ω,
        Measurable (fun p : SpaceTime => b ω p.1 p.2) →
        ∀ B : ℝ, 0 ≤ B → (∀ r y, |b ω r y| ≤ B) →
          |sourceFlow h b ω t i - driftConvolution b ω t (h * i)| ≤ B * ε h := by
  obtain ⟨ε, hε₀, hε, hRow⟩ := latticeConvolutionKernel_uniform_variation (T := T)
  refine ⟨ε, hε₀, hε, ?_⟩
  intro h hh t ht i b ω hbm B hB₀ hB
  let k := dampedRow h 0 t i
  let p := convolutionKernel t (h * i)
  let u (q : SpaceTime) := b ω q.1 q.2
  have hi (w : SpaceTime → ℝ) (hwm : Measurable w) (hw : Integrable w intensity) :
      Integrable (fun q => w q * u q) intensity := by
    refine (hw.norm.const_mul B).mono' (hwm.mul hbm).aestronglyMeasurable ?_
    exact ae_of_all _ fun q => by
      rw [norm_mul, Real.norm_eq_abs (u q)]
      exact (mul_le_mul_of_nonneg_left (hB q.1 q.2) (norm_nonneg (w q))).trans_eq (mul_comm _ _)
  have hki := hi k (measurable_dampedRow hh 0 i |>.comp
    ((measurable_const (a := t)).prodMk measurable_id)) (undampedRow_mass hh ht.1 i).1
  have hpi := hi p (measurable_convolutionKernel t (h * i)) (integrable_convolutionKernel t (h * i))
  have heq : k = latticeConvolutionKernel h t (h * i) :=
    funext (dampedRow_zero_eq_latticeConvolutionKernel hh t i)
  have hRowInt : Integrable (fun q => |k q - p q|) intensity :=
    heq ▸ (hRow h hh t ht (h * i)).1
  have hRowBound :
      (∫ q, |k q - p q| ∂intensity) ≤ ε h := heq ▸ (hRow h hh t ht (h * i)).2
  change |(∫ q, k q * u q ∂intensity) - ∫ q, p q * u q ∂intensity| ≤ _
  rw [← integral_sub hki hpi]
  simp_rw [← sub_mul]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ q, B * |k q - p q| ∂intensity := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (hRowInt.const_mul B) (ae_of_all _ fun q => ?_)
      change |(k q - p q) * u q| ≤ B * |k q - p q|
      rw [abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB q.1 q.2) (abs_nonneg _)
    _ ≤ B * ε h := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hRowBound hB₀

end SBM.SelectionLatticeMild
