import SBM.SmoothBackwardLogLaplaceTest
import SBM.AbsorptionClosedHeatRegularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SBM

open private heatFlow_eq_gaussian_nonneg from SBM.AbsorptionClosedHeatRegularity

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- The fixed spatial envelope used for backward absorption from a
compactly supported terminal datum is integrable. -/
theorem integrable_exp_neg_abs_real : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have hp : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun x hx => by rw [abs_of_nonneg hx.le]) measurableSet_Ioi
  have hm : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Iic 0) :=
    (integrableOn_exp_Iic 0).congr_fun
      (fun x hx => by rw [abs_of_nonpos hx, neg_neg]) measurableSet_Iic
  have hu := hp.union hm
  have he : Ioi (0 : ℝ) ∪ Iic 0 = univ := eq_univ_of_forall fun x => by
    rcases le_or_gt x 0 with h | h
    · exact Or.inr h
    · exact Or.inl h
  rwa [he, integrableOn_univ] at hu

/-- An exponential spatial weight is preserved by the free heat
flow on each bounded time interval. -/
theorem exists_heatFlow_exp_envelope {f : ℝ → ℝ} (hf : Continuous f)
    {B T : ℝ} (hB : 0 ≤ B) (hfB : ∀ x, |f x| ≤ B * Real.exp (-|x|)) :
    ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc 0 T, ∀ x, |heatFlow f s x| ≤ C * Real.exp (-|x|) := by
  let ρ := Real.sqrt T
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  let q (z : ℝ) := Real.exp (ρ * |z|)
  have hq : Integrable q pointSourceStandardGaussian := by
    have hp : Integrable (fun z : ℝ => Real.exp (ρ * z)) pointSourceStandardGaussian :=
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) ρ
    have hm : Integrable (fun z : ℝ => Real.exp (-ρ * z)) pointSourceStandardGaussian :=
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-ρ)
    refine (hp.add hm).mono' ((Real.continuous_exp.comp ((continuous_const (y := ρ)).mul continuous_abs)).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    change ‖Real.exp (ρ * |z|)‖ ≤ Real.exp (ρ * z) + Real.exp (-ρ * z)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos hz, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  refine ⟨B * ∫ z, q z ∂pointSourceStandardGaussian,
    mul_nonneg hB (integral_nonneg fun _ => Real.exp_nonneg _), ?_⟩
  intro s hs x
  let w (z : ℝ) := f (Real.sqrt s * z + x)
  have hm : Measurable w := hf.measurable.comp ((measurable_id.const_mul _).add_const _)
  have hDom (z : ℝ) : |w z| ≤ (B * Real.exp (-|x|)) * q z := by
    refine (hfB (Real.sqrt s * z + x)).trans ?_
    have htri := abs_sub (Real.sqrt s * z + x) (Real.sqrt s * z)
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)] at htri
    have he : -|Real.sqrt s * z + x| ≤ -|x| + ρ * |z| := by
      have hh := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs.2) (abs_nonneg z)
      linarith
    rw [show q z = Real.exp (ρ * |z|) from rfl, mul_assoc B (Real.exp (-|x|)), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hB
  have hw : Integrable w pointSourceStandardGaussian :=
    (hq.const_mul (B * Real.exp (-|x|))).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hDom z))
  rw [heatFlow_eq_gaussian_nonneg f hs.1 x]
  calc
    _ ≤ ∫ z, |w z| ∂pointSourceStandardGaussian := abs_integral_le_integral_abs
    _ ≤ ∫ z, (B * Real.exp (-|x|)) * q z ∂pointSourceStandardGaussian :=
      integral_mono hw.abs (hq.const_mul _) hDom
    _ = _ := by rw [integral_const_mul]; ring

/-- Heat evolution of compactly supported bounded data has one
exponential envelope throughout any bounded time horizon. -/
theorem exists_heatFlow_compact_exp_envelope {f : ℝ → ℝ} (hf : Continuous f)
    (hcompact : HasCompactSupport f) {T : ℝ} (_hT : 0 ≤ T) :
    ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc 0 T, ∀ x, |heatFlow f s x| ≤ C * Real.exp (-|x|) := by
  obtain ⟨M, hM⟩ := (hcompact.image hf.abs).bddAbove
  obtain ⟨R, hR⟩ := hcompact.isBounded.subset_closedBall (0 : ℝ)
  let B := max M 0 * Real.exp R
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hfB (x : ℝ) : |f x| ≤ B * Real.exp (-|x|) := by
    by_cases hx : x ∈ tsupport f
    · have hh := hR hx
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh
      calc
        |f x| ≤ max M 0 := (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
        _ ≤ B * Real.exp (-|x|) := by
          dsimp only [B]
          rw [mul_assoc, ← Real.exp_add]
          exact le_mul_of_one_le_right (le_max_right _ _) (Real.one_le_exp_iff.mpr (by linarith))
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact mul_nonneg hB (Real.exp_nonneg _)
  exact exists_heatFlow_exp_envelope (T := T) hf hB hfB

/-- A smooth nonnegative compactly supported terminal datum has actual
backward absorption tests with a common integrable spatial envelope. -/
theorem exists_smoothBackwardLogLaplaceTest_with_exp_envelope {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f) (hf₀ : ∀ x, 0 ≤ f x)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ (G : ℝ × ℝ → ℝ) (M C : ℝ), 0 ≤ C ∧ BackwardAbsorptionLogLaplaceTest f G T M ∧
      ∀ s ∈ Icc 0 T, ∀ x, G (s, x) ≤ C * Real.exp (-|x|) := by
  obtain ⟨M, _, u, _, hu, hG, _⟩ := exists_smoothBackwardLogLaplaceTest hf hcompact hf₀ hT
  obtain ⟨C, hC, hEnv⟩ := exists_heatFlow_compact_exp_envelope hf.continuous hcompact hT
  refine ⟨backwardAbsorptionTest T u, M, C, hC, hG, ?_⟩
  intro s hs x
  have hS : T - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have he := (hu (T - s, x) ⟨hS.1, mem_univ _⟩).2
  exact (he.le.trans (quadraticAbsorptionMap_le_heatFlow f u 0 (T - s) x)).trans
    ((le_abs_self _).trans (by simpa only [sub_zero] using hEnv _ hS x))

end SBM
