import SBM.CanonicalSelectedRateIntegrability
import SBM.SelectionSourceMacrobox
import SBM.SelectedSourceVersion
import SBM.RegularizedProposalPolicy

open MeasureTheory ProbabilityTheory Filter Set
open SBM.SelectionSignProjection SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget
open SBM.SelectionSourceMacrobox SBM.SelectionOccupationMoments

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {W : WhiteNoise F} {μ : Measure Base}
variable {η m D : ℝ} {u : Field Ω} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

/-- The actual stopped occupation has the archived moments from the
rescaled macrobox estimates on a spatially continuous version. -/
theorem RegularizedCanonicalSlotAlignment.selected_occupation_moments_of_macrobox_version
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (hη : 0 ≤ η) (hm : 0 < m) (i : ℕ) (hAP : P (A i) ≠ 0)
    (hX : Measurable (X i)) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (v : Field Ω) (hv : Measurable (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    (hv₀ : ∀ ω t x, 0 ≤ v ω t x)
    (hvEq : ∀ t > 0, ∀ x, (fun ω => v ω t x) =ᵐ[P] fun ω => max (u ω t x) 0)
    (hwi : Integrable w) (hwm : Measurable w) (hw₀ : ∀ y, 0 ≤ w y)
    (hsupp : ∀ y ∉ Icc (-2 : ℝ) 2, w y = 0)
    {C c K : ℝ} (hc : 0 < c) (hK : 0 < K) (hsmall : η / Real.sqrt m ≤ c / 8) :
    let s := sourceGridClock m i
    let Q := P[|A i]
    let V (ω : Ω) (z : SpaceTime) := v ω z.1 z.2
    let F' (z : Ω × SpaceTime) := rescaledField m s (X i z.1) (V z.1) z.2.1 z.2.2
    (∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, Integrable (fun ω => F' (ω, z)) Q) →
    (∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2,
      (∫ ω, F' (ω, z) ∂Q) ≤ C * z.1 ^ (-(1 / 2 : ℝ))) →
    (∀ z ∈ occupationWindow, c ≤ ∫ ω, F' (ω, z) ∂Q) →
    (∀ z ∈ occupationWindow, MemLp (fun ω => F' (ω, z)) 2 Q) →
    (∀ z ∈ occupationWindow, (∫ ω, F' (ω, z) ^ 2 ∂Q) ≤ K) →
      let M := fun ω => normalizedMass m s (J.occupation i ω)
      MemLp M 2 Q ∧
      (Real.sqrt (c / 2) / 2 * ((c / 2) ^ 2 / K)) *
        ((1 / 2) * ∫ y in Icc (-1 : ℝ) 1, w y) ≤ (∫ ω, M ω ∂Q) ∧
      (∫ ω, M ω ^ 2 ∂Q) ≤ 2 * C * (∫ y, w y) ^ 2 := by
  intro s Q V F' hI hUpper hMean h₂ hSq M
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hAP
  letI := sourceMeasure_finite hwi hw₀
  have hQ : Q ≪ P := cond_absolutelyContinuous
  have hF (z : Ω × SpaceTime) : 0 ≤ F' z := div_nonneg (hv₀ _ _ _) (Real.sqrt_nonneg _)
  have hFm : Measurable F' := by
    have ht : Measurable (fun z : Ω × SpaceTime => s + m * z.2.1) :=
      measurable_const.add (measurable_snd.fst.const_mul _)
    have hx : Measurable (fun z : Ω × SpaceTime => X i z.1 + Real.sqrt m * z.2.2) :=
      (hX.comp measurable_fst).add (measurable_snd.snd.const_mul _)
    exact (hv.comp (measurable_fst.prodMk (ht.prodMk hx))).div_const _
  obtain ⟨hFI, hLp, hLower, hSquare⟩ := sourceMeasure_moments hwi hw₀ hsupp hFm hF hc hK
    (div_nonneg hη (Real.sqrt_nonneg _)) hsmall hI hUpper hMean h₂ hSq
  let U (ω : Ω) (z : SpaceTime) := max (u ω z.1 z.2) 0
  have hs₀ : 0 ≤ s := by dsimp [s]; rw [sourceGridClock_eq_mul]; positivity
  have hVU : F' =ᵐ[Q.prod (sourceMeasure w)] fun z : Ω × SpaceTime =>
      rescaledField m s (X i z.1) (U z.1) z.2.1 z.2.2 :=
    rescaledField_ae_eq_on_sourceMeasure hm hs₀ hwi hw₀ hX V U hv (hu.max measurable_const)
      (fun t ht x => hQ.ae_le (hvEq t ht x))
  let C' (z : Ω × SpaceTime) := regularizedCoeff (η / Real.sqrt m) (F' z)
  let C₀ (z : Ω × SpaceTime) := regularizedCoeff (η / Real.sqrt m)
    (rescaledField m s (X i z.1) (U z.1) z.2.1 z.2.2)
  have hCC : C' =ᵐ[Q.prod (sourceMeasure w)] C₀ :=
    hVU.fun_comp (regularizedCoeff (η / Real.sqrt m))
  have hCm : Measurable C' := by unfold C' regularizedCoeff; fun_prop
  have hC₂ : Integrable (fun z => C' z ^ 2) (Q.prod (sourceMeasure w)) :=
    hFI.mono' (hCm.pow_const _).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact regularizedCoeff_sq_le (by positivity) (hF z))
  have hCI := ((memLp_two_iff_integrable_sq hCm.aestronglyMeasurable).2 hC₂).integrable one_le_two
  have hEq : M =ᵐ[Q] fun ω => ∫ z, C' (ω,z) ∂sourceMeasure w := by
    have hCI₀ := hCI.congr hCC
    filter_upwards [hQ.ae_le (J.occupation_formula i), hCI₀.prod_right_ae,
      Measure.ae_ae_eq_curry_of_prod hCC] with ω hω hi hEq
    have hVeq : J.occupation i ω = proposalRate m (X i ω) η (U ω) w := by
      funext r
      rw [hω r]
      unfold proposalRate
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [U, regularizedCoeff, max_assoc, max_self]
    change normalizedMass m s (J.occupation i ω) = _
    rw [hVeq, normalizedMass_rescaled hm s (X i ω) η (U ω) w]
    exact (sourceMeasure_integral_eq hwm hw₀ hi).symm.trans (integral_congr_ae hEq.symm)
  refine ⟨(memLp_congr_ae hEq).2 hLp, ?_, ?_⟩
  · exact hLower.trans_eq (integral_congr_ae hEq.symm)
  · exact (le_of_eq (integral_congr_ae (hEq.fun_comp (fun z : ℝ => z ^ 2)))).trans hSquare

/-- The actual occupation on a selected random-center slot has the
archived moments from the rescaled field's macrobox bounds. The
deterministic parabolic identity is applied at each actual center. -/
theorem RegularizedCanonicalSlotAlignment.selected_occupation_moments_of_macrobox
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (hη : 0 ≤ η) (hm : 0 < m) (i : ℕ) (hAP : P (A i) ≠ 0)
    (hX : Measurable (X i)) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hwi : Integrable w) (hwm : Measurable w) (hw₀ : ∀ y, 0 ≤ w y)
    (hsupp : ∀ y ∉ Icc (-2 : ℝ) 2, w y = 0)
    {C c K : ℝ} (hc : 0 < c) (hK : 0 < K) (hsmall : η / Real.sqrt m ≤ c / 8) :
    let s := sourceGridClock m i
    let Q := P[|A i]
    let V (ω : Ω) (z : SpaceTime) := max (u ω z.1 z.2) 0
    let F' (z : Ω × SpaceTime) := rescaledField m s (X i z.1) (V z.1) z.2.1 z.2.2
    (∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, Integrable (fun ω => F' (ω, z)) Q) →
    (∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2,
      (∫ ω, F' (ω, z) ∂Q) ≤ C * z.1 ^ (-(1 / 2 : ℝ))) →
    (∀ z ∈ occupationWindow, c ≤ ∫ ω, F' (ω, z) ∂Q) →
    (∀ z ∈ occupationWindow, MemLp (fun ω => F' (ω, z)) 2 Q) →
    (∀ z ∈ occupationWindow, (∫ ω, F' (ω, z) ^ 2 ∂Q) ≤ K) →
      let M := fun ω => normalizedMass m s (J.occupation i ω)
      MemLp M 2 Q ∧
      (Real.sqrt (c / 2) / 2 * ((c / 2) ^ 2 / K)) *
        ((1 / 2) * ∫ y in Icc (-1 : ℝ) 1, w y) ≤ (∫ ω, M ω ∂Q) ∧
      (∫ ω, M ω ^ 2 ∂Q) ≤ 2 * C * (∫ y, w y) ^ 2 := by
  exact J.selected_occupation_moments_of_macrobox_version hη hm i hAP hX hu
    (fun ω t x => max (u ω t x) 0) (hu.max measurable_const) (fun _ _ _ => le_max_right _ _)
    (fun _ _ _ => ae_eq_rfl) hwi hwm hw₀ hsupp hc hK hsmall

end SBM
