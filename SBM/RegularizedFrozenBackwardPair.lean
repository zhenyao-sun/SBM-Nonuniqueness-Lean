import SBM.RegularizedFrozenAbsorptionTest
import SBM.RegularizedFrozenBackwardHeat
import SBM.FrozenBackwardWalshProcess
import SBM.SelectionLatticeNegativePartBracket

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

open SBM.SelectionLatticeCoordinate

/-- The actual backward absorption pairing of the lower field and the
backward heat pairing of the gap use two fixed processes from the same
Walsh noise. Their terminal integrands are fixed once for the whole slab. -/
theorem PrescribedRegularizedMildOn.exists_frozen_backward_pair
    {η a H T M : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haH : a ≤ H) (hHT : H ≤ T)
    {f ρ : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u)
    (V : PrescribedRegularizedMildOn W η T f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hbI : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hcI : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    (hFreezeB : ∀ ω r x, a < r → b ω r x = 0)
    (hFreezeC : ∀ ω r x, a < r → c ω r x = 0)
    {G : ℝ × ℝ → ℝ} (h : BackwardAbsorptionLogLaplaceTest ρ G H M)
    {D : ℝ → ℝ} (hD : Integrable D) (hGD : ∀ s ∈ Icc 0 H, ∀ x, G (s, x) ≤ D x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ)
    {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    let ψ (s x : ℝ) := heatFlow φ (H - s) x
    ∃ J K : PredictableL2 F,
      (∀ z, J.val z = if a ≤ z.2.1 ∧ z.2.1 < H then
        G z.2 * regularizedCoeff η (v z.1 z.2.1 z.2.2) else 0) ∧
      (∀ z, K.val z = if a ≤ z.2.1 ∧ z.2.1 < H then
        ψ z.2.1 z.2.2 * (regularizedCoeff η (u z.1 z.2.1 z.2.2) -
          regularizedCoeff η (v z.1 z.2.1 z.2.2)) else 0) ∧
      ∀ t ∈ Icc a H,
        (∀ᵐ ω ∂P, (∫ x, G (t, x) * v ω t x) - (∫ x, G (a, x) * v ω a x) =
          W.walshProcess J t ω + ∫ s in a..t, ∫ x, ((1 / 2 : ℝ) * G (s, x) ^ 2) * v ω s x) ∧
        (∀ᵐ ω ∂P, (∫ x, ψ t x * (u ω t x - v ω t x)) - (∫ x, ψ a x * (u ω a x - v ω a x)) =
          W.walshProcess K t ω) := by
  intro ψ
  let g (z : Ω × SpaceTime) := G z.2 * regularizedCoeff η (v z.1 z.2.1 z.2.2)
  let k (z : Ω × SpaceTime) := ψ z.2.1 z.2.2 *
    (regularizedCoeff η (u z.1 z.2.1 z.2.2) - regularizedCoeff η (v z.1 z.2.1 z.2.2))
  have hGU (t : ℝ) (ht : t ∈ Icc a H) :
      ∃ J : PredictableL2 F, (∀ z, J.val z = if a ≤ z.2.1 ∧ z.2.1 < t then g z else 0) ∧
        ∀ᵐ ω ∂P, (∫ x, G (t, x) * v ω t x) - (∫ x, G (a, x) * v ω a x) =
          W.walshIntegral.integral J ω + ∫ s in a..t, ∫ x, ((1 / 2 : ℝ) * G (s, x) ^ 2) * v ω s x := by
    obtain ⟨J, hJ, hEq⟩ := V.exists_frozen_absorption_test hη ha ht.1 ht.2 (ht.2.trans hHT)
      hf hfI hc hcI hFreezeC h hD hGD
    refine ⟨J, fun z => ?_, hEq⟩
    rw [hJ]
    by_cases hz : a ≤ z.2.1 ∧ z.2.1 < t <;> simp [g, hz]
  have hKUV (t : ℝ) (ht : t ∈ Icc a H) :
      ∃ K : PredictableL2 F, (∀ z, K.val z = if a ≤ z.2.1 ∧ z.2.1 < t then k z else 0) ∧
        ∀ᵐ ω ∂P, (∫ x, ψ t x * (u ω t x - v ω t x)) - (∫ x, ψ a x * (u ω a x - v ω a x)) =
          W.walshIntegral.integral K ω := by
    obtain ⟨X, hX, hXE⟩ := U.exists_frozen_backward_heat hη ha ht.1 ht.2 (ht.2.trans hHT)
      hf hfI hb hbI hFreezeB hφ hφI hB
    obtain ⟨Y, hY, hYE⟩ := V.exists_frozen_backward_heat hη ha ht.1 ht.2 (ht.2.trans hHT)
      hf hfI hc hcI hFreezeC hφ hφI hB
    let K := subtractWalshInputs X Y
    have hKint : W.walshIntegral.integral K = W.walshIntegral.integral X - W.walshIntegral.integral Y := by
      simpa [sub_eq_add_neg] using W.walshIntegral.linear 1 (-1) X Y K
        (ae_of_all _ fun z => by simp [K, subtractWalshInputs, sub_eq_add_neg])
    refine ⟨K, ?_, ?_⟩
    · intro z
      change X.val z - Y.val z = _
      rw [hX, hY]
      by_cases hz : a ≤ z.2.1 ∧ z.2.1 < t <;> simp [k, ψ, hz, mul_sub]
    · have hψm (s : ℝ) : Measurable (ψ s) :=
        (measurable_heatFlow_pair hφ.measurable).comp (measurable_const.prodMk measurable_id)
      have hψI (s : ℝ) : Integrable (ψ s) := integrable_heatFlow_L1 hφI _
      have haT : a ∈ Icc 0 T := ⟨ha.le, haH.trans hHT⟩
      have htT : t ∈ Icc 0 T := ⟨ha.le.trans ht.1, ht.2.trans hHT⟩
      filter_upwards [hXE, hYE, Lp.coeFn_sub (W.walshIntegral.integral X) (W.walshIntegral.integral Y),
        (U.test_integrable haT (hψm a) (hψI a)).1, (V.test_integrable haT (hψm a) (hψI a)).1,
        (U.test_integrable htT (hψm t) (hψI t)).1, (V.test_integrable htT (hψm t) (hψI t)).1] with
        ω hXω hYω hCoeff hu₀ hv₀ hu₁ hv₁
      change (∫ x, ψ t x * u ω t x) - (∫ x, ψ a x * u ω a x) =
        W.walshIntegral.integral X ω at hXω
      change (∫ x, ψ t x * v ω t x) - (∫ x, ψ a x * v ω a x) =
        W.walshIntegral.integral Y ω at hYω
      simp_rw [mul_sub]
      rw [integral_sub hu₁ hv₁, integral_sub hu₀ hv₀, hKint, hCoeff, Pi.sub_apply]
      linarith
  obtain ⟨J, hJ, _⟩ := hGU H ⟨haH, le_rfl⟩
  obtain ⟨K, hK, _⟩ := hKUV H ⟨haH, le_rfl⟩
  refine ⟨J, K, hJ, hK, fun t ht => ?_⟩
  obtain ⟨Jₜ, hJₜ, hJE⟩ := hGU t ht
  obtain ⟨Kₜ, hKₜ, hKE⟩ := hKUV t ht
  constructor
  · filter_upwards [hJE, W.walshProcess_of_frozen_backward ha ht.2 J Jₜ g hJ hJₜ] with ω h₁ h₂
    simpa only [h₂] using h₁
  · filter_upwards [hKE, W.walshProcess_of_frozen_backward ha ht.2 K Kₜ k hK hKₜ] with ω h₁ h₂
    simpa only [h₂] using h₁

end SBM
