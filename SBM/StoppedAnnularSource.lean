import SBM.SelectionAnnularMass
import SBM.StoppedTestSourceBudget
import SBM.Duhamel
import SBM.FrozenParabolicAbsorption

open Filter MeasureTheory Set

namespace SBM

open SelectionScreenedVariance

open private intensity_restrict_interval from SBM.WalshCrossRate

/-- The backward annular heat test of the stopped source is controlled
by the source's local variation and its total variation. -/
theorem expected_stopped_annular_source_le
    {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω} [IsFiniteMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) {a t r h K l center : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hr : 0 < r) (hh : t - a ≤ h)
    {τ : Ω → ℝ} (hτ : Measurable τ) {S : Field Ω}
    (hSm : Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2))
    (hSI : Integrable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) (P.prod intensity))
    (hBudget : ∀ᵐ ω ∂Q, (∫ p in Ioc a t ×ˢ (univ : Set ℝ), |S ω p.1 p.2| ∂intensity) ≤ K)
    (hLocal : ∀ᵐ ω ∂Q, (∫ p in Ioc a t ×ˢ {x : ℝ | |x - center| ≤ 4 * r}, |S ω p.1 p.2| ∂intensity) ≤ l)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    (hs : ∀ x, φ x ≠ 0 → 3 * r / 4 ≤ |x - center| ∧ |x - center| ≤ 3 * r) :
    (∫ ω, (∫ v in a..t, if v ≤ τ ω then ∫ x, heatFlow φ (t - v) x * S ω v x else 0) ∂Q) ≤
      l + (Real.sqrt 2 * Real.exp (-(r ^ 2) / (64 * h))) * K := by
  let ψ (v x : ℝ) := heatFlow φ (t - v) x
  let ν := volume.restrict (Ioc a t)
  let V := ν.prod (volume : Measure ℝ)
  let U := {p : SpaceTime | |p.2 - center| ≤ 4 * r}
  let b (ω : Ω) := ∫ v in a..t, if v ≤ τ ω then ∫ x, ψ v x * S ω v x else 0
  have hψ : Measurable (fun p : SpaceTime => ψ p.1 p.2) :=
    (measurable_heatFlow_pair hφ).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hψ₀ (v x : ℝ) : 0 ≤ ψ v x := heatFlow_nonneg_of_nonneg hφ₀ _ _
  have hψB (v x : ℝ) : |ψ v x| ≤ 1 :=
    abs_heatFlow_le hφ (fun x => (abs_of_nonneg (hφ₀ x)).trans_le (hφ₁ x)) _ _
  have hb : Integrable b Q :=
    (integrable_stopped_source_of_path_budget hQP ha hat zero_le_one hτ S hSm hSI hBudget
      ψ hψ hψB).1
  have hU : MeasurableSet U := measurableSet_le (continuous_abs.measurable.comp (measurable_snd.sub measurable_const)) measurable_const
  have hμ : intensity.restrict (Ioc a t ×ˢ (univ : Set ℝ)) = V := intensity_restrict_interval ha
  have hμU : V.restrict U = intensity.restrict (Ioc a t ×ˢ {x : ℝ | |x - center| ≤ 4 * r}) := by
    rw [← hμ, Measure.restrict_restrict hU]
    congr 1
    ext p
    change (|p.2 - center| ≤ 4 * r ∧ p.1 ∈ Ioc a t ∧ p.2 ∈ univ) ↔
      p.1 ∈ Ioc a t ∧ |p.2 - center| ≤ 4 * r
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, mem_univ _⟩⟩
  have hBound : ∀ᵐ ω ∂Q, b ω ≤ l + (Real.sqrt 2 * Real.exp (-(r ^ 2) / (64 * h))) * K := by
    filter_upwards [hQP.ae_le hSI.prod_right_ae, hBudget, hLocal] with ω hω hK hl
    let s (p : SpaceTime) := |S ω p.1 p.2|
    have hS : Integrable s V := hμ ▸ hω.abs.integrableOn
    let g (p : SpaceTime) := if p.1 ≤ τ ω then ψ p.1 p.2 * S ω p.1 p.2 else 0
    have hgM : Measurable g := Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (hψ.mul (hSm.comp (measurable_const.prodMk measurable_id))) measurable_const
    have hg : Integrable g V := by
      apply hS.mono' hgM.aestronglyMeasurable
      exact ae_of_all _ fun p => by
        by_cases hp : p.1 ≤ τ ω
        · simp only [g, if_pos hp, Real.norm_eq_abs, abs_mul, s]
          exact mul_le_of_le_one_left (abs_nonneg _) (hψB p.1 p.2)
        · simp [g, hp, s]
    have hgEq : (∫ p, g p ∂V) = b ω := by
      rw [integral_prod _ hg]
      change (∫ v, ∫ x, g (v, x) ∂volume ∂ν) = _
      rw [show b ω = ∫ v in a..t, if v ≤ τ ω then ∫ x, ψ v x * S ω v x else 0 from rfl,
        intervalIntegral.integral_of_le hat]
      apply integral_congr_ae
      exact ae_of_all _ fun v => by by_cases hv : v ≤ τ ω <;> simp [g, hv]
    let lag (p : SpaceTime) := t - max a p.1
    have hlag (p : SpaceTime) : lag p ≤ h := (sub_le_sub_left (le_max_left _ _) _).trans hh
    have hgAbs : Integrable (fun p => s p * heatFlow φ (lag p) p.2) V := by
      have hmap : Measurable (fun p : SpaceTime => heatFlow φ (lag p) p.2) :=
        (measurable_heatFlow_pair hφ).comp
          ((measurable_const.sub (measurable_const.max measurable_fst)).prodMk measurable_snd)
      have hB (p : SpaceTime) : ‖heatFlow φ (lag p) p.2‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        exact abs_heatFlow_le hφ (fun x => (abs_of_nonneg (hφ₀ x)).trans_le (hφ₁ x)) _ _
      simpa only [mul_comm] using hS.bdd_mul hmap.aestronglyMeasurable ⟨1, hB⟩
    have hSupportV : ∀ᵐ p ∂V, p.1 ∈ Ioc a t :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ hp => ae_of_all _ fun _ => hp)
    have hdom : b ω ≤ ∫ p, s p * heatFlow φ (lag p) p.2 ∂V := by
      rw [← hgEq]
      apply integral_mono_ae hg hgAbs
      filter_upwards [hSupportV] with p hp
      change p.1 ∈ Ioc a t at hp
      have he : lag p = t - p.1 := by dsimp [lag]; rw [max_eq_right hp.1.le]
      rw [he]
      by_cases htτ : p.1 ≤ τ ω
      · rw [show g p = ψ p.1 p.2 * S ω p.1 p.2 from if_pos htτ, mul_comm (ψ p.1 p.2)]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (hψ₀ _ _)
      · rw [show g p = 0 from if_neg htτ]
        exact mul_nonneg (abs_nonneg _) (hψ₀ _ _)
    let φ₀ (x : ℝ) := φ (center + x)
    have hφ₀m : Measurable φ₀ := hφ.comp (measurable_const.add measurable_id)
    have hSupp (x : ℝ) (hx : φ₀ x ≠ 0) : 3 * r / 4 ≤ |x| ∧ |x| ≤ 3 * r := by
      simpa only [add_sub_cancel_left] using hs (center + x) hx
    have hAnn := SelectionAnnularMass.annular_source_le hS (ae_of_all _ fun _ => abs_nonneg _)
      (y := fun p : SpaceTime => p.2 - center) (measurable_snd.sub measurable_const)
      hφ₀m (fun x => hφ₀ (center + x)) (fun x => hφ₁ (center + x)) hr hlag hSupp
    have hTranslate (p : SpaceTime) : heatFlow φ₀ (lag p) (p.2 - center) = heatFlow φ (lag p) p.2 := by
      simpa only [add_sub_cancel] using heatFlow_translate φ center (lag p) (p.2 - center)
    simp_rw [hTranslate] at hAnn
    apply hdom.trans (hAnn.trans ?_)
    rw [show {p : SpaceTime | |p.2 - center| ≤ 4 * r} = U from rfl, hμU, ← hμ]
    exact add_le_add hl (mul_le_mul_of_nonneg_left hK (by positivity))
  have hi := integral_mono_ae hb (integrable_const _) hBound
  simpa only [b, integral_const, measureReal_univ_eq_one, one_smul] using hi

end SBM
