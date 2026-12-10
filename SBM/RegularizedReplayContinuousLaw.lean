import SBM.HeatFieldContinuousModification
import SBM.RegularizedConvolutionMomentLaw

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace SBM

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {P : Measure Ω} {Q : Measure Ξ}

/-- A positive-time observation law determines the convolution-part
law also at time zero, where the part is set to zero. -/
theorem convolutionPart_law_of_positiveObservationLaw {v : Field Ω} {u : Field Ξ}
    (hv : ∀ p : SpaceTime, Measurable (fun ω => v ω p.1 p.2))
    (hu : ∀ p : SpaceTime, Measurable (fun ω => u ω p.1 p.2))
    (hLaw : ∀ (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
      P.map (fun ω i => v ω (site i).1 (site i).2) = Q.map (fun ω i => u ω (site i).1 (site i).2))
    {k : ℕ} (site : Fin k → SpaceTime) :
    P.map (fun ω i => regularizedTentConvolutionPart v ω (site i).1 (site i).2) =
      Q.map (fun ω i => regularizedTentConvolutionPart u ω (site i).1 (site i).2) := by
  let pos (i : Fin k) : SpaceTime := if 0 < (site i).1 then site i else (1, (site i).2)
  let transform (a : Fin k → ℝ) (i : Fin k) :=
    if 0 < (site i).1 then a i - heatFlow tent (site i).1 (site i).2 else 0
  have hpos (i : Fin k) : 0 < (pos i).1 := by
    by_cases hi : 0 < (site i).1 <;> simp [pos, hi]
  have hTransform : Measurable transform := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : 0 < (site i).1
    · have hEval : Measurable (fun a : Fin k → ℝ => a i) := measurable_pi_apply i
      simpa only [transform, if_pos hi] using hEval.sub_const (heatFlow tent (site i).1 (site i).2)
    · simp only [transform, if_neg hi]
      exact measurable_const
  have hPosV : Measurable (fun ω i => v ω (pos i).1 (pos i).2) := measurable_pi_lambda _ fun i => hv (pos i)
  have hPosU : Measurable (fun ω i => u ω (pos i).1 (pos i).2) := measurable_pi_lambda _ fun i => hu (pos i)
  have hEq {E : Type} (field : Field E) :
      (fun ω i => regularizedTentConvolutionPart field ω (site i).1 (site i).2) =
        transform ∘ fun ω i => field ω (pos i).1 (pos i).2 := by
    funext ω i
    by_cases hi : 0 < (site i).1 <;> simp [regularizedTentConvolutionPart, transform, pos, hi]
  rw [hEq v, hEq u, ← Measure.map_map hTransform hPosV, ← Measure.map_map hTransform hPosU, hLaw k pos hpos]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : StochasticBasis Ξ Q}

/-- A field with the actual tent reference law at positive times
has a jointly continuous modification of its convolution part on
the nonnegative time-space half-plane. -/
theorem exists_continuousReplayConvolutionPart (W : WhiteNoise F) {η : ℝ} (hη : 0 ≤ η)
    (u : Field Ξ) (v : Field Ω)
    (hv : ∀ p : SpaceTime, Measurable (fun ω => v ω p.1 p.2))
    (hu : ∀ p : SpaceTime, Measurable (fun ω => u ω p.1 p.2))
    (hLaw : ∀ (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
      P.map (fun ω i => v ω (site i).1 (site i).2) = Q.map (fun ω i => u ω (site i).1 (site i).2))
    (hMild : ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t x ∧
        ∀ᵐ ω ∂Q, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω)
    (hNorm : ∀ p : SpaceTime, MemLp (fun ω => u ω p.1 p.2) 12 Q ∧
      eLpNorm (fun ω => u ω p.1 p.2) 12 Q ≤ ENNReal.ofReal (regularizedTwelfthMomentBound p.1)) :
    ∃ Y : (ℝ × ℝ) → Ω → ℝ, (∀ z : ℝ × ℝ, 0 ≤ z.1 → Measurable (Y z)) ∧
      (∀ ω, ContinuousOn (fun z => Y z ω) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      ∀ z : ℝ × ℝ, 0 ≤ z.1 → Y z =ᵐ[P] fun ω => regularizedTentConvolutionPart v ω z.1 z.2 := by
  let X (z : ℝ × ℝ) (ω : Ω) := regularizedTentConvolutionPart v ω z.1 z.2
  let U (z : ℝ × ℝ) (ω : Ξ) := regularizedTentConvolutionPart u ω z.1 z.2
  have hX (z : ℝ × ℝ) : Measurable (X z) := by
    by_cases hz : 0 < z.1
    · simpa only [X, regularizedTentConvolutionPart, if_pos hz] using (hv z).sub_const (heatFlow tent z.1 z.2)
    · simpa only [X, regularizedTentConvolutionPart, if_neg hz] using measurable_const (a := (0 : ℝ))
  have hU (z : ℝ × ℝ) : Measurable (U z) := by
    by_cases hz : 0 < z.1
    · simpa only [U, regularizedTentConvolutionPart, if_pos hz] using (hu z).sub_const (heatFlow tent z.1 z.2)
    · simpa only [U, regularizedTentConvolutionPart, if_neg hz] using measurable_const (a := (0 : ℝ))
  refine exists_continuousModification_heatField X (fun z _ => hX z) ?_
  intro T hT
  let K := (44 * regularizedTwelfthMomentBound T / Real.sqrt Real.pi) ^ 6
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro z w hz hw
  let site : Fin 2 → SpaceTime := fun i => if i = 0 then z else w
  let test (a : Fin 2 → ℝ) := ENNReal.ofReal (|a 0 - a 1| ^ (12 : ℕ))
  have ht : Measurable test :=
    (((measurable_pi_apply (0 : Fin 2)).sub (measurable_pi_apply (1 : Fin 2))).abs.pow_const 12).ennreal_ofReal
  have hXV : Measurable (fun ω i => X (site i) ω) := measurable_pi_lambda _ fun i => hX _
  have hUV : Measurable (fun ω i => U (site i) ω) := measurable_pi_lambda _ fun i => hU _
  have hTransfer : (∫⁻ ω, ENNReal.ofReal (|X z ω - X w ω| ^ (12 : ℕ)) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (|U z ω - U w ω| ^ (12 : ℕ)) ∂Q := by
    calc
      _ = ∫⁻ a, test a ∂P.map (fun ω i => X (site i) ω) := by
        rw [lintegral_map ht hXV]
        simp [test, site]
      _ = ∫⁻ a, test a ∂Q.map (fun ω i => U (site i) ω) := by
        rw [convolutionPart_law_of_positiveObservationLaw hv hu hLaw site]
      _ = _ := by rw [lintegral_map ht hUV]; simp [test, site]
  have hInput (p : SpaceTime) (hp : p.1 ∈ Ioo 0 T) :
      MemLp (fun ω => u ω p.1 p.2) 12 Q ∧
        eLpNorm (fun ω => u ω p.1 p.2) 12 Q ≤ ENNReal.ofReal (regularizedTwelfthMomentBound T) :=
    ⟨(hNorm p).1, (hNorm p).2.trans (ENNReal.ofReal_le_ofReal (monotone_regularizedTwelfthMomentBound hp.2.le))⟩
  have hBound := W.regularizedTentConvolutionPart_increment_twelfth hη u hMild hInput hw hz z.2 w.2
  have hPow : ∀ x : ℝ, |x| ^ (12 : ℕ) = x ^ 12 := fun x => (by decide : Even (12 : ℕ)).pow_abs x
  have hI := MemLp.integrable_norm_pow (p := 12) hBound.1 (by norm_num)
  rw [hTransfer]
  simp_rw [hPow]
  rw [← ofReal_integral_eq_lintegral_ofReal (by simpa only [Real.norm_eq_abs, hPow] using hI)
    (ae_of_all _ fun _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal hBound.2.2

end SBM
