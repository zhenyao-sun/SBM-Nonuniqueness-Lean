import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Topology

namespace SBM

variable {Ω X : Type} [MeasurableSpace Ω] [TopologicalSpace X] [FirstCountableTopology X]
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- A uniform second moment lets expectation against any fixed event
inherit joint continuity of each path. -/
theorem continuous_setIntegral_of_path_continuity {U : X → Ω → ℝ}
    (hPath : ∀ ω, Continuous (fun p => U p ω)) (hMeas : ∀ p, Measurable (U p))
    {M : ℝ} (hM : 0 ≤ M)
    (hMom : ∀ p, Integrable (fun ω => U p ω ^ 2) P ∧ (∫ ω, U p ω ^ 2 ∂P) ≤ M)
    (A : Set Ω) : Continuous (fun p => ∫ ω in A, U p ω ∂P) := by
  apply continuous_of_uniform_approx_of_continuous
  intro D hD
  obtain ⟨ε, hε, hεD⟩ := Metric.mem_uniformity_dist.mp hD
  let δ := ε / (2 * (1 + M))
  have hδ : 0 < δ := div_pos hε (by linarith)
  let C (x : ℝ) := x / (1 + δ * |x|)
  have hden (x : ℝ) : 0 < 1 + δ * |x| := by positivity
  have hC : Continuous C := continuous_id.div
    (continuous_const.add (continuous_const.mul continuous_abs)) (fun x => (hden x).ne')
  have hClip (x : ℝ) : |C x| ≤ δ⁻¹ := by
    rw [show |C x| = |x| / (1 + δ * |x|) by simp only [C, abs_div, abs_of_pos (hden x)]]
    apply (div_le_iff₀ (hden x)).mpr
    rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
    exact le_add_of_nonneg_left (inv_nonneg.mpr hδ.le)
  have hError (x : ℝ) : |x - C x| ≤ δ * x ^ 2 := by
    have he : x - C x = x * (δ * |x|) / (1 + δ * |x|) := by
      unfold C
      field_simp [(hden x).ne']
      ring
    rw [he, abs_div, abs_of_pos (hden x), abs_mul, abs_of_nonneg (mul_nonneg hδ.le (abs_nonneg x))]
    rw [show |x| * (δ * |x|) = δ * x ^ 2 by rw [← sq_abs x]; ring]
    exact div_le_self (by positivity) (le_add_of_nonneg_right (mul_nonneg hδ.le (abs_nonneg _)))
  let F (p : X) := ∫ ω in A, C (U p ω) ∂P
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => δ⁻¹)
    · exact Eventually.of_forall fun q => (hC.measurable.comp (hMeas q)).aestronglyMeasurable
    · exact Eventually.of_forall fun q => ae_of_all _ fun ω => by
        simpa only [Real.norm_eq_abs] using hClip (U q ω)
    · exact integrable_const _
    · exact ae_of_all _ fun ω => (hC.comp (hPath ω)).continuousAt
  refine ⟨F, hF, fun p => hεD ?_⟩
  change dist (∫ ω in A, U p ω ∂P) (F p) < ε
  let ν := P.restrict A
  have hI : Integrable (U p) ν := by
    have h₂ := (memLp_two_iff_integrable_sq (hMeas p).aestronglyMeasurable).mpr (hMom p).1
    exact (h₂.integrable (by norm_num)).integrableOn
  have hFI : Integrable (fun ω => C (U p ω)) ν :=
    (integrable_const (δ⁻¹ : ℝ)).mono' (hC.measurable.comp (hMeas p)).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hClip _)
  rw [Real.dist_eq]
  change |(∫ ω, U p ω ∂ν) - ∫ ω, C (U p ω) ∂ν| < ε
  rw [← integral_sub hI hFI, ← Real.norm_eq_abs]
  have hDom := ((hMom p).1.const_mul δ).integrableOn (s := A)
  refine (norm_integral_le_of_norm_le hDom (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]; exact hError _)).trans_lt ?_
  have hL := setIntegral_le_integral ((hMom p).1.const_mul δ) (ae_of_all P fun ω => by positivity)
    (s := A)
  rw [integral_const_mul, integral_const_mul] at hL
  rw [integral_const_mul]
  refine hL.trans_lt ((mul_le_mul_of_nonneg_left (hMom p).2 hδ.le).trans_lt ?_)
  have hde : δ * (2 * (1 + M)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith

end SBM
