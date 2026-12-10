import SBM.WalshRationalIdentification
import SBM.TestedCrossIdentification

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal InnerProductSpace

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Two tested martingales with the same cross compensators against
all rational noise coordinates have the same elementary pairings at
the tested time. The square energy then gives the Walsh representation. -/
theorem WhiteNoise.eq_walshIntegral_of_matching_crossMartingales
    (W : WhiteNoise F) (g : PredictableL2 F) (H : ℝ≥0)
    (X Y : ℝ≥0 → Ω → ℝ) (B : ℕ → ℝ≥0 → Ω → ℝ)
    (C D : ℕ → ℝ≥0 → Ω → ℝ)
    (hX : Martingale X F.nonnegativeFiltration P) (hY : Martingale Y F.nonnegativeFiltration P)
    (hB : ∀ k, Martingale (B k) F.nonnegativeFiltration P)
    (hXC : ∀ k, Martingale (fun t ω => X t ω * B k t ω - C k t ω) F.nonnegativeFiltration P)
    (hYD : ∀ k, Martingale (fun t ω => Y t ω * B k t ω - D k t ω) F.nonnegativeFiltration P)
    (hXm : ∀ t, MemLp (X t) 2 P) (hYm : ∀ t, MemLp (Y t) 2 P)
    (hBm : ∀ k t, MemLp (B k t) 2 P)
    (hCi : ∀ k t, Integrable (C k t) P) (hDi : ∀ k t, Integrable (D k t) P)
    (hCD : ∀ k t, t ≤ H → C k t =ᵐ[P] D k t)
    (hInc : ∀ k (a b : ℝ≥0) (hab : a ≤ b),
      (fun ω => B k b ω - B k a ω) =ᵐ[P]
        W.value (rationalSpatialRectangle k a b a.coe_nonneg hab))
    (hYH : Y H =ᵐ[P] (W.walshIntegral.integral g : Ω → ℝ))
    (hEnergy : ‖(hXm H).toLp (X H)‖ ^ 2 = ‖g.squareIntegrable.toLp g.val‖ ^ 2) :
    X H =ᵐ[P] (W.walshIntegral.integral g : Ω → ℝ) := by
  have hRep := W.eq_walshIntegral_of_rational_pairings g ((hXm H).toLp (X H)) hEnergy ?_
  · exact ((hXm H).coeFn_toLp).symm.trans (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 P => (f : Ω → ℝ)) hRep))
  intro k a b ha hab A hA
  let e := PredictableL2.elementary (rationalSpatialRectangle k a b ha hab) A hA
  change inner ℝ ((hXm H).toLp (X H)) (W.walshIntegral.integral e) =
    inner ℝ (g.squareIntegrable.toLp g.val) (e.squareIntegrable.toLp e.val)
  rw [← W.inner_walshIntegral g e]
  let a₀ : ℝ≥0 := ⟨a, ha⟩
  let b₀ : ℝ≥0 := ⟨b, ha.trans hab⟩
  have hXeq := integral_indicator_mul_testedCrossIncrement_clipped hX (hB k) (hXC k)
    (a := a₀) (b := b₀) (t := H) hab hA hXm (hBm k) (hCi k)
  have hYeq := integral_indicator_mul_testedCrossIncrement_clipped hY (hB k) (hYD k)
    (a := a₀) (b := b₀) (t := H) hab hA hYm (hBm k) (hDi k)
  have hEq :
      (∫ ω in A, X H ω * (B k b₀ ω - B k a₀ ω) ∂P) =
        ∫ ω in A, Y H ω * (B k b₀ ω - B k a₀ ω) ∂P := by
    rw [hXeq, hYeq]
    apply integral_congr_ae
    filter_upwards [(hCD k (min b₀ H) (min_le_right _ _)).filter_mono (ae_mono Measure.restrict_le_self),
      (hCD k (min a₀ H) (min_le_right _ _)).filter_mono (ae_mono Measure.restrict_le_self)] with ω hb ha
    rw [hb, ha]
  have hElem : (W.walshIntegral.integral e : Ω → ℝ) =ᵐ[P]
      A.indicator (fun ω => B k b₀ ω - B k a₀ ω) := by
    refine (W.walshIntegral.integral_elementary _ A hA).trans ?_
    filter_upwards [hInc k a₀ b₀ hab] with ω hω
    by_cases h : ω ∈ A
    · simpa only [indicator_of_mem h] using hω.symm
    · simp only [indicator_of_notMem h]
  have hAm := F.filtration.le a A hA
  rw [L2.inner_def, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  simp_rw [show ∀ ω : Ω, W.walshIntegral.integral e ω * (hXm H).toLp (X H) ω =
    (hXm H).toLp (X H) ω * W.walshIntegral.integral e ω from fun _ => mul_comm _ _,
    show ∀ ω : Ω, W.walshIntegral.integral e ω * W.walshIntegral.integral g ω =
      W.walshIntegral.integral g ω * W.walshIntegral.integral e ω from fun _ => mul_comm _ _]
  have hRepX : (fun ω => (hXm H).toLp (X H) ω * W.walshIntegral.integral e ω) =ᵐ[P]
      A.indicator (fun ω => X H ω * (B k b₀ ω - B k a₀ ω)) := by
    filter_upwards [(hXm H).coeFn_toLp, hElem] with ω hx he
    rw [hx, he]
    by_cases h : ω ∈ A <;> simp [h]
  have hRepY : (fun ω => W.walshIntegral.integral g ω * W.walshIntegral.integral e ω) =ᵐ[P]
      A.indicator (fun ω => Y H ω * (B k b₀ ω - B k a₀ ω)) := by
    filter_upwards [hYH, hElem] with ω hy he
    rw [← hy, he]
    by_cases h : ω ∈ A <;> simp [h]
  rw [integral_congr_ae hRepX, integral_congr_ae hRepY, integral_indicator hAm, integral_indicator hAm]
  exact hEq

end SBM
