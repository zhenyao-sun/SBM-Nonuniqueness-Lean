import SBM.ReplaySquareMoments
import SBM.ReplayTestedSquare

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SBM

variable [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]

attribute [local irreducible] TemperedPathSpace.testedValue testedPathDrift

set_option maxHeartbeats 1200000 in
/-- Use the replay's fourth moments and the fixed-time L² source
estimate to remove both regularizations in the tested square identity. -/
theorem replay_testedSquare_convergence
    {Ξ : ℕ → Type} [∀ n, MeasurableSpace (Ξ n)] {Q : ∀ n, Measure (Ξ n)}
    [∀ n, IsProbabilityMeasure (Q n)] {F : ∀ n, StochasticBasis (Ξ n) (Q n)}
    (W : ∀ n, WhiteNoise (F n)) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n) (hη₀ : Tendsto η atTop (𝓝 0))
    (U : ∀ n, RegularizedReplayState (W n) (η n) (BoundedPredictableField.tentHeat (F n)))
    (A : ∀ n, Ξ n → TemperedPathSpace) (hA : ∀ n, Measurable (A n))
    (hVersion : ∀ n t, 0 < t → ∀ x, (fun ω => (A n ω).testedValue t x) =ᵐ[Q n] fun ω => (U n).field ω t x)
    (hSupp : ∀ n, ∃ T R : ℝ, ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T ×ˢ Icc (-R) R → (U n).control ω r y = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hψ : Continuous (deriv (deriv φ))) (hψc : HasCompactSupport (deriv (deriv φ)))
    (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2)) (hΔ : Integrable (deriv (deriv φ)))
    {K D E R M : ℝ} (hK : ∀ x, |φ x| ≤ K) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hφs : ∀ x ∉ Icc (-R) R, φ x = 0) (hψs : ∀ x ∉ Icc (-R) R, deriv (deriv φ) x = 0)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hField : ∀ n u, u ∈ Icc 0 t → ∀ x,
      Integrable (fun ω => (A n ω).testedValue u x ^ 4) (Q n) ∧
        (∫ ω, (A n ω).testedValue u x ^ 4 ∂Q n) ≤ M)
    (g : ∀ n, Ξ n → ℝ) (hg : ∀ n, Measurable[(F n).filtration s] (g n))
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hgb : ∀ n ω, ‖g n ω‖ ≤ K₀) :
    let L (n : ℕ) (u : ℝ) (ω : Ξ n) :=
      testedPathDrift φ (deriv (deriv φ)) (∫ x, φ x * tent x) u (A n ω)
    let S (n : ℕ) (u : ℝ) (ω : Ξ n) := ∫ r in 0..u, ∫ x, φ x *
      regularizedDriftSource (η n) (U n).control (U n).field ω r x
    (∀ n u, u ∈ ({s, t} : Set ℝ) → MemLp (S n u) 2 (Q n)) →
    (∀ u ∈ ({s, t} : Set ℝ), Tendsto (fun n => eLpNorm (S n u) 2 (Q n)) atTop (𝓝 0)) →
    Tendsto (fun n => testedIncrementExpectation (Q n) (g n) s t
      (testedCompensatedProduct (L n) (L n) (fun u ω => testedPathPositiveSquareCompensator φ u (A n ω))))
      atTop (𝓝 0) := by
  intro L S hS hS₀
  let I := ∫ x, φ x * tent x
  let ψ := deriv (deriv φ)
  let bound := 8 * (8 * ((2 * R) ^ 4 * (K ^ 4 * M) + I ^ 4) +
    (1 / 2 : ℝ) ^ 4 * (t ^ 4 * ((2 * R) ^ 4 * (E ^ 4 * M))))
  have hSlab (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) : u ∈ Icc 0 t := by
    rcases (show u = s ∨ u = t from by simpa using hu) with rfl | rfl
    · exact ⟨hs.le, hst⟩
    · exact ⟨hs.le.trans hst, le_rfl⟩
  have hφsq : HasCompactSupport (fun x => φ x ^ 2) :=
    by simpa only [pow_two] using (hφc.mul_left : HasCompactSupport (φ * φ))
  have hL₂ (n : ℕ) (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) :
      MemLp (L n u) 2 (Q n) ∧ testedL2Norm (Q n) (L n u) ≤ Real.sqrt (1 + bound) := by
    have hm : Measurable (L n u) :=
      (continuous_testedPathDrift hφ.continuous hφc hψ hψc I u).measurable.comp (hA n)
    apply testedL2Norm_le_of_secondMoment hm (secondMoment_of_fourthMoment hm ?_)
    exact testedPathDrift_fourthMoment (A n) (hA n) (hSlab u hu) hφ.continuous hψ hφc hψc
      hR hM hφs hψs hK hE (hField n) I
  have hRate (n : ℕ) (u : ℝ) (hu : u ∈ ({s, t} : Set ℝ)) {θ : ℝ → ℝ}
      (hc : Continuous θ) (hb : ∀ z, θ z ^ 4 ≤ 1 + z ^ 4) :
      let Y (ω : Ξ n) := testedPathTimeIntegral θ (fun x => φ x ^ 2) u (A n ω)
      Integrable (Y : Ξ n → ℝ) (Q n) ∧
        (Integrable (fun ω => Y ω ^ 2) (Q n) ∧
          (∫ ω, Y ω ^ 2 ∂Q n) ≤ 1 + t ^ 4 * ((2 * R) ^ 4 * ((K ^ 2) ^ 4 * (1 + M)))) := by
    intro Y
    have hm : Measurable Y :=
      (continuous_testedPathTimeIntegral hc (hφ.continuous.pow 2) hφsq u).measurable.comp (hA n)
    have hv := secondMoment_of_fourthMoment hm
      (testedSquareRate_fourthMoment (A n) (hA n) (hSlab u hu) hφ.continuous hφc hc hR hM
        hφs hK hb (hField n))
    exact ⟨(testedL2Norm_le_of_secondMoment hm hv).1.integrable (by norm_num), hv⟩
  refine replay_testedSquare_cylinder_increment_tendsto_zero W η hη U A hA hVersion hSupp
    hφ hφ₁ hφ₂ hΔ hK hD hE hs hst g hg hK₀ hgb
    (fun n u hu => (hL₂ n u hu).1) hS ?_ ?_ ⟨_, fun n u hu => (hL₂ n u hu).2⟩ ?_ ?_
  · exact fun n u hu => (hRate n u hu (continuous_id.max continuous_const) posPart_fourth_le).1
  · intro n u hu
    have hσ : Continuous (regularizedCoeff (η n)) :=
      (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add continuous_const)).sub continuous_const
    exact (hRate n u hu (hσ.pow 2) (regularizedCoeff_square_fourth_le (hη n))).1
  · intro u hu
    simpa only [testedL2Norm, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hS₀ u hu)
  · intro u hu
    exact testedSquareRate_error_tendsto_zero hη hη₀ A hA hφ.continuous hφc u
      (fun n => (hRate n u hu Real.continuous_sqrt sqrt_fourth_le).2)

end SBM
