import SBM.GaussianCharacteristicGrid
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw

open MeasureTheory ProbabilityTheory Set Filter Complex MeasurableSpace
open scoped ENNReal

namespace SBM

/-- Local conditional first and second moments, with summable
third-moment and variance errors, determine the conditional
Gaussian characteristic function over the interval. -/
theorem setIntegral_gaussianPhase_eq_of_local {Ω : Type} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℝ mΩ) {s t : ℝ} (hst : s ≤ t)
    (X : ℝ → Ω → ℝ) (hX : ∀ r ∈ Icc s t, Measurable[ℱ r] (X r))
    {σ : ℝ} (hσ : 0 ≤ σ) (C₂ C₃ : ℝ)
    (hints : ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, a ≤ b →
      Integrable (X b - X a) μ ∧ Integrable (fun ω => (X b ω - X a ω) ^ 2) μ ∧
        Integrable (fun ω => |X b ω - X a ω| ^ 3) μ)
    (h₁ : ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, a ≤ b → ∀ H : Ω → ℂ,
      Measurable[ℱ a] H → (∀ ω, ‖H ω‖ ≤ 1) →
        (∫ ω, H ω * ((X b ω - X a ω : ℝ) : ℂ) ∂μ) = 0)
    (h₂ : ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, a ≤ b → ∀ H : Ω → ℂ,
      Measurable[ℱ a] H → (∀ ω, ‖H ω‖ ≤ 1) →
        ‖∫ ω, H ω * (((X b ω - X a ω) ^ 2 - σ * (b - a) : ℝ) : ℂ) ∂μ‖ ≤
          C₂ * (b - a) * Real.sqrt (b - a))
    (h₃ : ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, a ≤ b →
      (∫ ω, |X b ω - X a ω| ^ 3 ∂μ) ≤ C₃ * (b - a) * Real.sqrt (b - a))
    (u : ℝ) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, gaussianPhase u (X t ω - X s ω) ∂μ) =
      Complex.exp (-((u ^ 2 * σ / 2) * (t - s) : ℝ)) * (μ.real A : ℂ) := by
  let H (r : ℝ) : Ω → ℂ := A.indicator (fun ω => gaussianPhase u (X r ω - X s ω))
  let f (r : ℝ) := ∫ ω, H r ω ∂μ
  let q := u ^ 2 * σ / 2
  have hHm (r : ℝ) (hr : r ∈ Icc s t) : Measurable[ℱ r] (H r) := by
    have hA' := ℱ.mono hr.1 A hA
    have hX' := (hX s ⟨le_rfl, hst⟩).mono (ℱ.mono hr.1) le_rfl
    letI : MeasurableSpace Ω := ℱ r
    have hphase : Measurable (gaussianPhase u) := by unfold gaussianPhase; fun_prop
    exact (hphase.comp ((hX r hr).sub hX')).indicator hA'
  have hHb (r : ℝ) (ω : Ω) : ‖H r ω‖ ≤ 1 := by
    by_cases hω : ω ∈ A
    · simp only [H, Set.indicator_of_mem hω, norm_gaussianPhase, le_refl]
    · simp only [H, Set.indicator_of_notMem hω, norm_zero, zero_le_one]
  have hnorm (r : ℝ) : ‖f r‖ ≤ 1 := by
    exact (norm_integral_le_of_norm_le (integrable_const (1 : ℝ)) (ae_of_all _ (hHb r))).trans
      (by simp [measureReal_def])
  have hfs : f s = (μ.real A : ℂ) := by
    unfold f H
    simp only [sub_self, gaussianPhase, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero]
    rw [integral_indicator (ℱ.le s A hA), setIntegral_const, Complex.real_smul, mul_one]
  have hft : f t = ∫ ω in A, gaussianPhase u (X t ω - X s ω) ∂μ :=
    integral_indicator (ℱ.le s A hA)
  rw [← hft, ← hfs]
  apply eq_exponential_of_local_characteristic_error hst f (q := q) (by unfold q; positivity)
    (4 * |u| ^ 3 * C₃ + (u ^ 2 / 2) * C₂) (q ^ 2)
  intro a ha b hb hab
  let Z : Ω → ℝ := X b - X a
  let δ := b - a
  have hδ : 0 ≤ δ := sub_nonneg.mpr hab
  have hZ : Measurable Z :=
    ((hX b hb).mono (ℱ.le b) le_rfl).sub ((hX a ha).mono (ℱ.le a) le_rfl)
  have hI := hints a ha b hb hab
  have hHB : (∫ ω, H a ω * gaussianPhase u (Z ω) ∂μ) = f b := by
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    by_cases hw : ω ∈ A
    · simp only [H, Set.indicator_of_mem hw, Z, Pi.sub_apply, ← gaussianPhase_add]
      ring_nf
    · simp only [H, Set.indicator_of_notMem hw, zero_mul]
  have hEuler := norm_integral_gaussianPhase_step_le ((hHm a ha).mono (ℱ.le a) le_rfl)
    (hHb a) hZ hI.1 hI.2.1 hI.2.2 u (σ * δ) (h₁ a ha b hb hab _ (hHm a ha) (hHb a))
    (h₂ a ha b hb hab _ (hHm a ha) (hHb a)) (h₃ a ha b hb hab)
  rw [hHB] at hEuler
  have hEuler' :
      ‖f b - (1 - (q * δ : ℝ)) * f a‖ ≤
        (4 * |u| ^ 3 * C₃ + u ^ 2 / 2 * C₂) * δ * Real.sqrt δ := by
    convert hEuler using 1 <;> simp only [f, q, δ] <;> push_cast <;> ring_nf
  let r : ℂ := Complex.exp (-(q * δ : ℝ))
  let l : ℂ := 1 - (q * δ : ℝ)
  have hdiff : ‖l - r‖ ≤ (q * δ) ^ 2 := by
    rw [norm_sub_rev]
    exact norm_exp_neg_real_sub_linear_le (mul_nonneg (by unfold q; positivity) hδ)
  change ‖f b - r * f a‖ ≤ _
  have heq : f b - r * f a = (f b - l * f a) + (l - r) * f a := by ring
  rw [heq]
  calc
    _ ≤ ‖f b - l * f a‖ + ‖l - r‖ * ‖f a‖ := by rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ _ + (q * δ) ^ 2 * 1 :=
      add_le_add hEuler' (mul_le_mul hdiff (hnorm a) (norm_nonneg _) (sq_nonneg _))
    _ = _ := by unfold δ; ring

end SBM
