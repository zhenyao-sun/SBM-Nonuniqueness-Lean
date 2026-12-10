import SBM.RegularizedReplayTiltedReward
import SBM.CriticalTiltedLogLimit

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The one-step reward for the actual tilted gap keeps the full
negative part of its log ratio. This is the increment dominated by
the true telescoping log mass. -/
theorem RegularizedReplayState.frozen_tilted_entropy_log_reward_unclipped
    {η a m A : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hm : 0 < m) (center : ℝ)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitU : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 (a + m) → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 (a + m) → 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc a (a + m), ∀ᵐ ω ∂P, ∀ x, V.field ω r x ≤ U.field ω r x)
    {T : ℝ} (hT : a + m ≤ T) {D : ℝ → Ω → ℝ}
    (hD : Martingale D F.filtration P) (hD₀ : ∀ r ω, 0 ≤ D r ω)
    (hDT : (∫ ω, D T ω ∂P) = 1)
    {G : Set Ω} (hG : MeasurableSet[F.filtration a] G)
    {d : Ω → ℝ} (hd : ∀ᵐ ω ∂P, ω ∈ G → 0 < d ω)
    (hDa : ∀ᵐ ω ∂P, ω ∈ G → D a ω = d ω * ∫ x, U.field ω a x - V.field ω a x)
    (hDb : ∀ᵐ ω ∂P, ω ∈ G → D (a + m) ω = d ω * ∫ x, U.field ω (a + m) x - V.field ω (a + m) x)
    {δ δD : ℝ}
    (hδ : 0 < δ) (hδD : 0 < δD)
    (hStart : ∀ ω ∈ G, δ ≤ ∫ x, U.field ω a x - V.field ω a x)
    (hStartD : ∀ ω ∈ G, δD ≤ D a ω)
    {mass₀ z K R Y C : ℝ} (hmass₀ : 0 ≤ mass₀) (hz : 0 ≤ z) (hK : 1 ≤ K) (hR : 0 < R)
    (hzK : z ≤ Real.exp (-(K / 2)) / K) (hηK : η / Real.sqrt m ≤ (K ^ 5)⁻¹)
    (hMass₀ : ∀ ω ∈ G, (∫ x, U.field ω a x) ≤ mass₀)
    (hGap₀ : ∀ ω ∈ G, (∫ x, U.field ω a x - V.field ω a x) / m ≤ z)
    (hY₀ : ∀ ω ∈ G,
      (∫ x, Real.exp (-(3 / 16 : ℝ) * ((x - center) / Real.sqrt m) ^ 2) *
        V.field ω a x) / m ≤ Y)
    (hMom : ∀ ω ∈ G,
      let g (x : ℝ) := (U.field ω a (center + Real.sqrt m * x) -
        V.field ω a (center + Real.sqrt m * x)) / Real.sqrt m
      Integrable (fun x => x ^ 2 * g x) ∧ (∫ x, x ^ 2 * g x) ≤ R * ∫ x, g x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφI : Integrable φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφB : ∀ x, φ x ≤ 1)
    (hC : 0 ≤ C) (hΔB : ∀ x, |deriv (deriv φ) x| ≤ C * Real.sqrt (φ x))
    (hcore : ∀ x, |x| ≤ 1 / 2 → φ x = 1)
    (hsupp : ∀ x ∉ Icc (-1 : ℝ) 1, φ x = 0) :
    let Q := likelihoodMeasure P (D T)
    let reward (ω : Ω) := min K (Real.log (D (a + m) ω / D a ω))
    let c := Real.exp (-(2 * intervalAbsorptionBarrierAmplitude * Real.exp (15 / 16)) * Y) *
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Real.sqrt (2 * R) + 1 / 2) ^ 2)) / 2)
    ∀ᵐ ω ∂Q, ω ∈ G →
      (c / 4 * Real.log K - (Real.sqrt 2 / 2 + 168 + 200 * C)) / (42 + 20 * C) - 1 ≤
        Q[reward | F.filtration a] ω := by
  intro Q reward c
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ (hD₀ T)) hDT
  have hK₀ := zero_le_one.trans hK
  have hInt := (condExp_tilted_log_bounds F.filtration hD (le_add_of_nonneg_right hm.le)
    hT hD₀ hDT hK₀).1
  refine condExp_reward_ge_of_clipped (F.filtration.le a) hInt hK₀ hG ?_
  intro n
  exact U.frozen_tilted_entropy_log_reward hη ha hm center hf hfI hBf V hInitU hInitV
    hSupU hSupV hPosU hPosV hOrd hT hD hD₀ hDT hG hd hDa hDb hδ hδD hStart hStartD
    hmass₀ hz hK hR hzK hηK hMass₀ hGap₀ hY₀ hMom hφ hφI hφ₀ hφB hC hΔB hcore hsupp
    (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) n))

end SBM
