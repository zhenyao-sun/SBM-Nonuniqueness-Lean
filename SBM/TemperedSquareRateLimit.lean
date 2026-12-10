import SBM.TemperedSquareRateMoments

open MeasureTheory Set Filter Topology

namespace SBM

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
variable {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
variable [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]

/-- A uniform square-root-rate second moment makes the square
compensator error vanish in L¹ as the regularization goes to zero. -/
theorem testedSquareRate_error_tendsto_zero
    {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n) (hη₀ : Tendsto η atTop (𝓝 0))
    (A : ∀ n, Ω n → TemperedPathSpace) (hA : ∀ n, Measurable (A n))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (t : ℝ)
    {M : ℝ}
    (hMom : ∀ n,
      let J (ω : Ω n) := testedPathTimeIntegral Real.sqrt (fun x => φ x ^ 2) t (A n ω)
      Integrable (fun ω => J ω ^ 2) (P n) ∧ (∫ ω, J ω ^ 2 ∂P n) ≤ M) :
    Tendsto (fun n => ∫ ω, |testedPathPositiveSquareCompensator φ t (A n ω) -
      testedPathTimeIntegral (fun z => regularizedCoeff (η n) z ^ 2)
        (fun x => φ x ^ 2) t (A n ω)| ∂P n) atTop (𝓝 0) := by
  have hφsq : HasCompactSupport (fun x => φ x ^ 2) :=
    by simpa only [pow_two] using (hφc.mul_left : HasCompactSupport (φ * φ))
  let J (n : ℕ) (ω : Ω n) := testedPathTimeIntegral Real.sqrt (fun x => φ x ^ 2) t (A n ω)
  have hJ (n : ℕ) : Measurable (J n) :=
    (continuous_testedPathTimeIntegral Real.continuous_sqrt (hφ.pow 2) hφsq t).measurable.comp (hA n)
  have hL (n : ℕ) : Integrable (J n) (P n) ∧ (∫ ω, J n ω ∂P n) ≤ 1 + M := by
    obtain ⟨hI, hB⟩ := hMom n
    have hDom := (integrable_const (1 : ℝ)).add hI
    have hLe (ω : Ω n) : |J n ω| ≤ 1 + J n ω ^ 2 := by
      nlinarith [sq_abs (J n ω), sq_nonneg (|J n ω| - 1 / 2)]
    have hInt := hDom.mono' (hJ n).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hLe ω)
    refine ⟨hInt, (integral_mono hInt hDom (fun ω => (le_abs_self _).trans (hLe ω))).trans ?_⟩
    change (∫ ω, (1 : ℝ) + J n ω ^ 2 ∂P n) ≤ 1 + M
    rw [integral_add (integrable_const _) hI]
    simpa using add_le_add_left hB 1
  have hh : Tendsto (fun n => (2 * Real.sqrt (η n)) * (1 + M)) atTop (𝓝 0) := by
    have hS := (Real.continuous_sqrt.continuousAt.tendsto.comp hη₀).const_mul (2 : ℝ)
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, zero_mul] using hS.mul_const (1 + M)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro n
  let E (ω : Ω n) := |testedPathPositiveSquareCompensator φ t (A n ω) -
    testedPathTimeIntegral (fun z => regularizedCoeff (η n) z ^ 2) (fun x => φ x ^ 2) t (A n ω)|
  have hσ : Continuous (regularizedCoeff (η n)) :=
    (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub continuous_const
  have hE : Measurable E :=
    (((continuous_testedPathPositiveSquareCompensator hφ hφc t).sub
      (continuous_testedPathTimeIntegral (hσ.pow 2) (hφ.pow 2) hφsq t)).abs.measurable.comp (hA n))
  have hB (ω : Ω n) : E ω ≤ (2 * Real.sqrt (η n)) * J n ω :=
    testedPathPositiveSquareCompensator_regularization_error hφ hφc (hη n) (A n ω)
  have hDom := (hL n).1.const_mul (2 * Real.sqrt (η n))
  have hInt := hDom.mono' hE.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ E ω from abs_nonneg _)]
    exact hB ω)
  calc
    (∫ ω, E ω ∂P n) ≤ ∫ ω, (2 * Real.sqrt (η n)) * J n ω ∂P n := integral_mono hInt hDom hB
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hL n).2 (by positivity)

end SBM
