import SBM.SelectedSourceConditionalChange
import SBM.SelectionSignedSourceMass

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace SBM

open SelectionSignedSourceMass

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1900000 in
/-- The selected signed source lower bound under the actual terminal
tilt, from the running likelihood through the common source stop.
This form permits a random start-measurable center through its
occupation rate. -/
theorem selected_signed_source_mass_le_of_likelihood
    (F : Filtration ℝ mΩ) {s m e D K B c : ℝ} (hm : 0 < m) (hD : 0 < D)
    (he : |e| = 1) (hB : 0 ≤ B)
    {E : Set Ω} (hE : MeasurableSet[F s] E) (hEP : P E ≠ 0)
    {L : Ω → ℝ} (hL : Measurable L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hLmean : (∫ ω, L ω ∂P) = 1) (hStart : P[L | F s] =ᵐ[P] 1)
    (G : Ω → ℝ → ℝ) (C : Ω → ℝ → ℝ) (τ : Ω → ℝ) (f : Ω → ℝ → ℝ)
    (hτ : Measurable τ) (hG₀ : ∀ ω r, 0 ≤ G ω r)
    (hCurrent : ∀ r ∈ Ioc s (s + m), P[L | F r] =ᵐ[P] fun ω => if ω ∈ E then
      denominator e (tilt D) (Real.sqrt m) (C ω (min r (τ ω))) else 1)
    (hRate : ∀ r ∈ Ioc s (s + m), StronglyMeasurable[F r] (fun ω => f ω r))
    (hProduct : ∀ᵐ r ∂volume.restrict (Ioc s (s + m)),
      Integrable (fun ω => L ω * f ω r) P)
    (hRealization : ∀ᵐ r ∂volume.restrict (Ioc s (s + m)), ∀ᵐ ω ∂P[|E],
      f ω r = e * stoppedSource e (tilt D) (Real.sqrt m) (C ω r) r (τ ω) (G ω r))
    (brownian : Set Ω)
    (hStop : {ω | τ ω < s + m} ⊆ brownian ∪ {ω | D ≤ normalizedMass m s (G ω)})
    (hBrownian : (P[|E]).real brownian ≤ B / D ^ 2)
    (hLarge : 2 * (Real.sqrt K * Real.sqrt (B + K)) ≤ c * D) :
    let P₀ := P[|E]
    let Q₀ := (likelihoodMeasure P L)[|E]
    (likelihoodMeasure P L) E ≠ 0 →
    Integrable (uncurry G) (P₀.prod (volume.restrict (Ioc s (s + m)))) →
    Integrable (uncurry f) (Q₀.prod (volume.restrict (Ioc s (s + m)))) →
    (∀ᵐ r ∂volume.restrict (Ioc s (s + m)), ∀ᵐ ω ∂P₀, r ≤ τ ω → |C ω r| ≤ D * Real.sqrt m) →
    MemLp (fun ω => normalizedMass m s (G ω)) 2 P₀ →
    c ≤ (∫ ω, normalizedMass m s (G ω) ∂P₀) →
    (∫ ω, normalizedMass m s (G ω) ^ 2 ∂P₀) ≤ K →
    (tilt D * (c / 2)) * m ≤ ∫ ω, (∫ r in s..s + m, f ω r) ∂Q₀ := by
  intro P₀ Q₀ hEQ hG hF hC hJ hmean hsecond
  classical
  letI : IsProbabilityMeasure P₀ := cond_isProbabilityMeasure hEP
  letI : IsProbabilityMeasure (likelihoodMeasure P L) :=
    likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hLmean
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hE₀ : ∀ᵐ ω ∂P₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.le s _ hE))
  have hChange : ∀ᵐ r ∂volume.restrict (Ioc s (s + m)), (∫ ω, f ω r ∂Q₀) =
      ∫ ω, denominator e (tilt D) (Real.sqrt m) (C ω (min r (τ ω))) *
        (e * stoppedSource e (tilt D) (Real.sqrt m) (C ω r) r (τ ω) (G ω r)) ∂P₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hProduct, hRealization] with r hr hp heq
    have hTilt := selected_source_expectation_of_likelihood F hr.1.le hE hEP hL hLi hL₀ hLmean
      hStart (hCurrent r hr) (hRate r hr) hp
    refine hTilt.trans (integral_congr_ae ?_)
    filter_upwards [hE₀, heq] with ω hω heω
    change (if ω ∈ E then denominator e (tilt D) (Real.sqrt m) (C ω (min r (τ ω))) else 1) *
      f ω r = _
    rw [if_pos hω, heω]
  exact signedSource_mass_lower hm hD he hB G C τ f brownian hτ hG₀ hG hF hC hChange
    hJ hmean hsecond hStop hBrownian hLarge

end SBM
