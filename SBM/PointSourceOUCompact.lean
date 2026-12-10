import SBM.PointSourceSpectralGaussian

open MeasureTheory ProbabilityTheory Set

namespace SBM

/-- The free Ornstein–Uhlenbeck transition density relative to the standard
Gaussian for the generator with drift `-x / 2`. -/
noncomputable def freeOUReferenceKernel (t x y : ℝ) : ℝ :=
  heatKernel (1 - Real.exp (-t)) (y - Real.exp (-(t / 2)) * x) / heatKernel 1 y

theorem freeOUReferenceKernel_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    0 < freeOUReferenceKernel t x y := by
  have hvar : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  exact div_pos (heatKernel_pos hvar _) (heatKernel_pos zero_lt_one _)

theorem continuous_freeOUReferenceKernel {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ => freeOUReferenceKernel t p.1 p.2) := by
  have hvar : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hmean : Continuous (fun p : ℝ × ℝ => p.2 - Real.exp (-(t / 2)) * p.1) := by fun_prop
  exact ((continuous_heatKernel hvar).comp hmean).div
    ((continuous_heatKernel zero_lt_one).comp continuous_snd)
    (fun p => (heatKernel_pos zero_lt_one p.2).ne')

/-- A uniform positive lower bound for the free relative kernel on a
compact rectangle. It is explicit in the radius and the transition time. -/
theorem freeOUReferenceKernel_compact_lower {t R : ℝ} (ht : 0 < t) :
    ∃ c > (0 : ℝ), ∀ x y : ℝ, |x| ≤ R → |y| ≤ R → c ≤ freeOUReferenceKernel t x y := by
  let v := 1 - Real.exp (-t)
  have hv : 0 < v := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hnorm : 0 < heatKernel 1 0 := heatKernel_pos zero_lt_one _
  refine ⟨heatKernel v (2 * R) / heatKernel 1 0, div_pos (heatKernel_pos hv _) hnorm, ?_⟩
  intro x y hx hy
  let m := Real.exp (-(t / 2))
  have hm₀ : 0 < m := Real.exp_pos _
  have hm₁ : m ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hxy : |y - m * x| ≤ 2 * R := by
    have hh := abs_sub y (m * x)
    rw [abs_mul, abs_of_pos hm₀] at hh
    have hx' : m * |x| ≤ R := by
      calc
        _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hm₁ (abs_nonneg x)
        _ ≤ R := by simpa only [one_mul] using hx
    exact hh.trans (by linarith)
  have hsquare : (y - m * x) ^ 2 ≤ (2 * R) ^ 2 := by
    rw [← sq_abs (y - m * x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hxy _
  have hP : heatKernel v (2 * R) ≤ heatKernel v (y - m * x) := by
    rw [heatKernel, if_pos hv, heatKernel, if_pos hv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsquare) (by positivity))
  calc
    _ ≤ heatKernel v (2 * R) / heatKernel 1 y :=
      div_le_div_of_nonneg_left (heatKernel_nonneg _ _) (heatKernel_pos zero_lt_one _)
        (heatKernel_le_at_zero zero_lt_one _)
    _ ≤ _ := div_le_div_of_nonneg_right hP (heatKernel_nonneg _ _)

/-- A bounded nonnegative path cost preserves a strictly positive fraction
of the unweighted kernel. This estimate uses a probability law and applies
to a bridge law once that law has been constructed. -/
theorem exp_neg_le_integral_exp_neg_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {cost : Ω → ℝ} (hm : Measurable cost) {B : ℝ}
    (h₀ : ∀ ω, 0 ≤ cost ω) (hB : ∀ ω, cost ω ≤ B) :
    Real.exp (-B) ≤ ∫ ω, Real.exp (-cost ω) ∂μ := by
  have hi : Integrable (fun ω => Real.exp (-cost ω)) μ := by
    refine (integrable_const (1 : ℝ)).mono' hm.neg.exp.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h₀ ω))
  calc
    _ = ∫ _ω, Real.exp (-B) ∂μ := by simp
    _ ≤ _ := integral_mono (integrable_const _) hi
      (fun ω => Real.exp_le_exp.mpr (neg_le_neg (hB ω)))

/-- Compact lower bound for the Gaussian relative kernel multiplied by a
bounded-cost probability weight. -/
theorem weightedOUReferenceKernel_compact_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℝ → ℝ → Measure Ω) (hμ : ∀ x y, IsProbabilityMeasure (μ x y))
    (cost : ℝ → ℝ → Ω → ℝ) (hm : ∀ x y, Measurable (cost x y))
    {t R B : ℝ} (ht : 0 < t) (h₀ : ∀ x y ω, 0 ≤ cost x y ω)
    (hB : ∀ x y ω, cost x y ω ≤ B) :
    ∃ c > (0 : ℝ), ∀ x y : ℝ, |x| ≤ R → |y| ≤ R →
      c ≤ freeOUReferenceKernel t x y * ∫ ω, Real.exp (-cost x y ω) ∂μ x y := by
  obtain ⟨c, hc, h⟩ := freeOUReferenceKernel_compact_lower (R := R) ht
  refine ⟨c * Real.exp (-B), mul_pos hc (Real.exp_pos _), ?_⟩
  intro x y hx hy
  haveI := hμ x y
  exact mul_le_mul (h x y hx hy)
    (exp_neg_le_integral_exp_neg_cost (μ x y) (hm x y) (h₀ x y) (hB x y))
    (Real.exp_pos _).le (freeOUReferenceKernel_pos ht x y).le

end SBM
