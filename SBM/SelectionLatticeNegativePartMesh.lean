import SBM.SelectionLatticeNegativePartTaylor
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Process.Filtration

namespace SBM.SelectionLatticeNegativePart

open MeasureTheory Set Filter Finset
open scoped Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integral_weight_centered (G : Filtration ℕ mΩ) (i : ℕ)
    {w z : Ω → ℝ} (hw : Measurable[G i] w) (hZ : Integrable z P)
    (hWZ : Integrable (w * z) P) (h0 : P[z | G i] =ᵐ[P] 0) :
    (∫ ω, w ω * z ω ∂P) = 0 := by
  calc
    _ = ∫ ω, P[w * z | G i] ω ∂P := (integral_condExp (G.le i)).symm
    _ = ∫ _ : Ω, (0 : ℝ) ∂P := by
      apply integral_congr_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable hWZ hZ, h0]
        with ω hω hz
      simp only [hω, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
    _ = 0 := integral_zero _ _

/-- The two expected discrete innovations cancel by conditional compensation.
The remaining scalar error is controlled by the mesh oscillation times its
energy and total absolute drift variation. -/
theorem abs_expected_test_partition_error_le
    (φ slope curvature : ℝ → ℝ) (hslope : Measurable slope) (hcurvature : Measurable curvature)
    {k L : ℝ}
    (hTaylor : ∀ x m b δ : ℝ, |m + b| ≤ δ → |m| ≤ δ →
      |φ (x + (m + b)) - φ x - (slope x * b) - curvature x * m ^ 2 / 2 - slope x * m| ≤
        k * δ * (m + b) ^ 2 + L * δ * |b|)
    (G : Filtration ℕ mΩ) (n : ℕ)
    (X M B A : ℕ → Ω → ℝ) (δ : Ω → ℝ)
    (hX : ∀ i < n, Measurable[G i] (X i))
    (hφ : ∀ i ≤ n, Integrable (fun ω => φ (X i ω)) P)
    (hm : ∀ i < n, Integrable (M i) P)
    (ha : ∀ i < n, Integrable (fun ω => M i ω ^ 2 - A i ω) P)
    (hl : ∀ i < n, Integrable (fun ω => slope (X i ω) * M i ω) P)
    (hq : ∀ i < n, Integrable (fun ω => (curvature (X i ω) / 2) *
      (M i ω ^ 2 - A i ω)) P)
    (hR : ∀ i < n, Integrable (fun ω => slope (X i ω) * B i ω +
      curvature (X i ω) * A i ω / 2) P)
    (hE : ∀ i < n, Integrable (fun ω =>
      k * δ ω * (M i ω + B i ω) ^ 2 + L * δ ω * |B i ω|) P)
    (hm0 : ∀ i < n, P[M i | G i] =ᵐ[P] 0)
    (ha0 : ∀ i < n, P[(fun ω => M i ω ^ 2 - A i ω) | G i] =ᵐ[P] 0)
    (hinc : ∀ i < n, ∀ᵐ ω ∂P, X (i + 1) ω = X i ω + (M i ω + B i ω) ∧
      |M i ω + B i ω| ≤ δ ω ∧ |M i ω| ≤ δ ω) :
    |(∫ ω, φ (X n ω) ∂P) - (∫ ω, φ (X 0 ω) ∂P) -
      ∑ i ∈ range n, ∫ ω, slope (X i ω) * B i ω +
        curvature (X i ω) * A i ω / 2 ∂P| ≤
      ∑ i ∈ range n, ∫ ω, k * δ ω * (M i ω + B i ω) ^ 2 +
        L * δ ω * |B i ω| ∂P := by
  let ψ (i : ℕ) := ∫ ω, φ (X i ω) ∂P
  let R (i : ℕ) (ω : Ω) := slope (X i ω) * B i ω +
    curvature (X i ω) * A i ω / 2
  let I (i : ℕ) (ω : Ω) := slope (X i ω) * M i ω +
    (curvature (X i ω) / 2) * (M i ω ^ 2 - A i ω)
  let D (i : ℕ) (ω : Ω) := φ (X (i + 1) ω) - φ (X i ω) -
    R i ω - I i ω
  let E (i : ℕ) (ω : Ω) :=
    k * δ ω * (M i ω + B i ω) ^ 2 + L * δ ω * |B i ω|
  have hI (i : ℕ) (hi : i < n) : (∫ ω, I i ω ∂P) = 0 := by
    have H : (∫ ω, I i ω ∂P) =
        (∫ ω, slope (X i ω) * M i ω ∂P) +
          ∫ ω, (curvature (X i ω) / 2) * (M i ω ^ 2 - A i ω) ∂P :=
      integral_add (hl i hi) (hq i hi)
    have h₁ : (∫ ω, slope (X i ω) * M i ω ∂P) = 0 :=
      integral_weight_centered G i (hslope.comp (hX i hi))
        (hm i hi) (hl i hi) (hm0 i hi)
    have h₂ : (∫ ω, (curvature (X i ω) / 2) * (M i ω ^ 2 - A i ω) ∂P) = 0 :=
      integral_weight_centered G i ((hcurvature.comp (hX i hi)).div_const 2)
        (ha i hi) (hq i hi) (ha0 i hi)
    rw [H, h₁, h₂, add_zero]
  have hD (i : ℕ) (hi : i < n) : |ψ (i + 1) - ψ i - ∫ ω, R i ω ∂P| ≤ ∫ ω, E i ω ∂P := by
    have hJ : Integrable (I i) P := (hl i hi).add (hq i hi)
    have hdiff : Integrable (fun ω => φ (X (i + 1) ω) - φ (X i ω)) P :=
      (hφ (i + 1) hi).sub (hφ i hi.le)
    have hDint : Integrable (D i) P := (hdiff.sub (hR i hi)).sub hJ
    have heq : (∫ ω, D i ω ∂P) = ψ (i + 1) - ψ i - ∫ ω, R i ω ∂P := by
      have H : (∫ ω, D i ω ∂P) =
          ((∫ ω, φ (X (i + 1) ω) - φ (X i ω) ∂P) -
            ∫ ω, R i ω ∂P) - ∫ ω, I i ω ∂P := by
        exact (integral_sub (hdiff.sub (hR i hi)) hJ).trans
          (congrArg (· - (∫ ω, I i ω ∂P)) (integral_sub hdiff (hR i hi)))
      rw [H, hI i hi, sub_zero, integral_sub (hφ (i + 1) hi) (hφ i hi.le)]
    rw [← heq]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hDint.abs (hE i hi) ?_)
    filter_upwards [hinc i hi] with ω hω
    have h₀ := hTaylor (X i ω) (M i ω) (B i ω) (δ ω) hω.2.1 hω.2.2
    dsimp only [D, R, I, E]
    rw [hω.1]
    convert h₀ using 1
    congr 1
    ring
  change |ψ n - ψ 0 - ∑ i ∈ range n, ∫ ω, R i ω ∂P| ≤
    ∑ i ∈ range n, ∫ ω, E i ω ∂P
  rw [← Finset.sum_range_sub ψ n, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => hD i (mem_range.mp hi))

/-- The compensated partition limit for smooth negative-part tests. -/
theorem abs_expected_smooth_test_partition_error_le
    {ε : ℝ} (hε : 0 < ε) (G : Filtration ℕ mΩ) (n : ℕ)
    (X M B A : ℕ → Ω → ℝ) (δ : Ω → ℝ)
    (hX : ∀ i < n, Measurable[G i] (X i))
    (hφ : ∀ i ≤ n, Integrable (fun ω => smoothNeg ε (X i ω)) P)
    (hm : ∀ i < n, Integrable (M i) P)
    (ha : ∀ i < n, Integrable (fun ω => M i ω ^ 2 - A i ω) P)
    (hl : ∀ i < n, Integrable (fun ω => smoothSlope ε (X i ω) * M i ω) P)
    (hq : ∀ i < n, Integrable (fun ω => (smoothCurvature ε (X i ω) / 2) *
      (M i ω ^ 2 - A i ω)) P)
    (hR : ∀ i < n, Integrable (fun ω => smoothSlope ε (X i ω) * B i ω +
      smoothCurvature ε (X i ω) * A i ω / 2) P)
    (hE : ∀ i < n, Integrable (fun ω =>
      (3 / (2 * ε ^ 2)) * δ ω * (M i ω + B i ω) ^ 2 + (2 * ε)⁻¹ * δ ω * |B i ω|) P)
    (hm0 : ∀ i < n, P[M i | G i] =ᵐ[P] 0)
    (ha0 : ∀ i < n, P[(fun ω => M i ω ^ 2 - A i ω) | G i] =ᵐ[P] 0)
    (hinc : ∀ i < n, ∀ᵐ ω ∂P, X (i + 1) ω = X i ω + (M i ω + B i ω) ∧
      |M i ω + B i ω| ≤ δ ω ∧ |M i ω| ≤ δ ω) :
    |(∫ ω, smoothNeg ε (X n ω) ∂P) - (∫ ω, smoothNeg ε (X 0 ω) ∂P) -
      ∑ i ∈ range n, ∫ ω, smoothSlope ε (X i ω) * B i ω +
        smoothCurvature ε (X i ω) * A i ω / 2 ∂P| ≤
      ∑ i ∈ range n, ∫ ω, (3 / (2 * ε ^ 2)) * δ ω * (M i ω + B i ω) ^ 2 +
        (2 * ε)⁻¹ * δ ω * |B i ω| ∂P := by
  have hslope : Measurable (smoothSlope ε) := (continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_smoothSlope hε x).continuousAt)).measurable
  have hcurvature : Measurable (smoothCurvature ε) := by
    unfold smoothCurvature smoothRadius
    fun_prop
  refine abs_expected_test_partition_error_le (smoothNeg ε) (smoothSlope ε) (smoothCurvature ε)
    hslope hcurvature ?_ G n X M B A δ hX hφ hm ha hl hq hR hE hm0 ha0 hinc
  intro x m b q hmb hm
  have h₀ := abs_smoothNeg_compensated_step_le hε (x := x) (A := 0) hmb hm
  have hq₀ : 0 ≤ q := (abs_nonneg m).trans hm
  have hUpper : smoothCurvature ε x * q * |b| ≤ (2 * ε)⁻¹ * q * |b| :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (smoothCurvature_le_inv hε x) hq₀) (abs_nonneg _)
  refine (le_of_eq ?_).trans (h₀.trans (add_le_add_left hUpper _))
  congr 1
  ring

end SBM.SelectionLatticeNegativePart
