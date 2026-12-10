import SBM.SelectionInteriorSource
import SBM.WalshCrossRate

open Filter MeasureTheory Set
open scoped ENNReal

namespace SBM

open private intensity_restrict_interval from SBM.WalshCrossRate

/-- The stopped normalized source has the archived power bound for
each source path. The moving section is handled by the dyadic budget. -/
theorem stopped_normalized_source_path_le
    {m a t θ b q B c τ center : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hat : a ≤ t) (hθ : 0 ≤ θ)
    (hc : 0 < c) (hq : 0 ≤ q) (hB : 0 ≤ B) (hbq : 0 < b - q)
    {S : SpaceTime → ℝ} (hSi : Integrable S intensity)
    {χ : ℝ → ℝ → ℝ} (hχ : Measurable (fun p : SpaceTime => χ p.1 p.2))
    (hχB : ∀ r x, 0 ≤ χ r x ∧ χ r x ≤ 1)
    (hχSupp : ∀ r ∈ Icc a t, ∀ x, χ r x ≠ 0 → |x - center| ≤ 2 * (m + (r - a)) ^ θ)
    (hBudget : ∀ r ∈ Icc a t,
      (∫ p in Ioc a r ×ˢ {x : ℝ | |x - center| ≤ 2 * (m + (r - a)) ^ θ}, |S p| ∂intensity) ≤
        B * (m + (r - a)) ^ b)
    {M : ℝ → ℝ} (hM : Measurable M)
    (hFloor : ∀ r ∈ Ioc a t, r ≤ τ → c * (m + (r - a)) ^ q ≤ M r) :
    let ν := volume.restrict (Ioc a t)
    let A (p : SpaceTime) := if p.1 ≤ τ then χ p.1 p.2 * |S p| / M p.1 else 0
    (∫ p, A p ∂ν.prod volume) ≤
      (B * 2 ^ q / (c * (1 - (1 / 2 : ℝ) ^ (b - q)))) * (m + (t - a)) ^ (b - q) := by
  intro ν A
  let νₓ := ν.prod (volume : Measure ℝ)
  let μ := νₓ.withDensity (fun p => ENNReal.ofReal |S p|)
  let v (p : SpaceTime) := p.1 - a
  let C (p : SpaceTime) := if p.1 ∈ Ioc a t then χ p.1 p.2 else 0
  let f (p : SpaceTime) := if p.1 ∈ Ioc a t ∧ p.1 ≤ τ then C p / M p.1 else 0
  have hνₓ : intensity.restrict (Ioc a t ×ˢ (univ : Set ℝ)) = νₓ :=
    intensity_restrict_interval ha
  have hS : Integrable (fun p => |S p|) νₓ := hνₓ ▸ hSi.abs.integrableOn
  have hμFin : μ univ < ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hS (ae_of_all _ fun _ => abs_nonneg _)]
    exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure μ := ⟨hμFin⟩
  have hAC : μ ≪ νₓ := withDensity_absolutelyContinuous _ _
  have hTime : ∀ᵐ p ∂νₓ, p.1 ∈ Ioc a t :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hp => ae_of_all _ fun _ => hp)
  have hCm : Measurable C := Measurable.ite (measurable_fst measurableSet_Ioc) hχ measurable_const
  have hf : Measurable f := Measurable.ite
    ((measurable_fst measurableSet_Ioc).inter (measurableSet_le measurable_fst measurable_const))
    (hCm.div (hM.comp measurable_fst)) measurable_const
  have hCe (p : SpaceTime) (hp : p.1 ∈ Ioc a t) : C p = χ p.1 p.2 := if_pos hp
  have hf₀ (p : SpaceTime) : 0 ≤ f p := by
    by_cases hp : p.1 ∈ Ioc a t ∧ p.1 ≤ τ
    · have hpos : 0 < m + (p.1 - a) := add_pos hm (sub_pos.mpr hp.1.1)
      have hm₀ : 0 < M p.1 := (mul_pos hc (Real.rpow_pos_of_pos hpos _)).trans_le (hFloor _ hp.1 hp.2)
      rw [show f p = C p / M p.1 from if_pos hp, hCe p hp.1]
      exact div_nonneg (hχB p.1 p.2).1 hm₀.le
    · exact le_of_eq (show f p = 0 from if_neg hp).symm
  have hC (p : SpaceTime) : 0 ≤ C p ∧ C p ≤ 1 := by
    by_cases hp : p.1 ∈ Ioc a t
    · rw [hCe p hp]
      exact hχB p.1 p.2
    · rw [show C p = 0 from if_neg hp]
      exact ⟨le_rfl, zero_le_one⟩
  have hTimeμ : ∀ᵐ p ∂μ, p.1 ∈ Ioc a t := hAC.ae_le hTime
  have hV : ∀ᵐ p ∂μ, 0 ≤ v p ∧ v p ≤ t - a :=
    hTimeμ.mono fun _ hp => ⟨sub_nonneg.mpr hp.1.le, sub_le_sub_right hp.2 _⟩
  have hSupp (p : SpaceTime) (hp : C p ≠ 0) : |p.2 - center| ≤ 2 * (m + v p) ^ θ := by
    by_cases h : p.1 ∈ Ioc a t
    · rw [hCe p h] at hp
      exact hχSupp _ ⟨h.1.le, h.2⟩ _ hp
    · exact False.elim (hp (if_neg h))
  have hfl : ∀ᵐ p ∂μ, f p ≤ C p / (c * (m + v p) ^ q) := by
    filter_upwards [hTimeμ] with p hp
    have hpos : 0 < m + v p := add_pos hm (sub_pos.mpr hp.1)
    have hFloor₀ := mul_pos hc (Real.rpow_pos_of_pos hpos q)
    by_cases h : p.1 ≤ τ
    · rw [show f p = C p / M p.1 from if_pos ⟨hp, h⟩]
      exact div_le_div_of_nonneg_left (hC p).1 hFloor₀ (hFloor _ hp h)
    · rw [show f p = 0 from if_neg (fun he => h he.2)]
      exact div_nonneg (hC p).1 hFloor₀.le
  have hv : Measurable v := measurable_fst.sub_const a
  have hb (u : ℝ) (hu : u ∈ Icc 0 (t - a)) :
      μ.real {p | v p ≤ u ∧ |p.2 - center| ≤ 2 * (m + u) ^ θ} ≤ B * (m + u) ^ b := by
    let V := {p : SpaceTime | v p ≤ u ∧ |p.2 - center| ≤ 2 * (m + u) ^ θ}
    have hVm : MeasurableSet V :=
      (measurableSet_le hv measurable_const).inter (measurableSet_le (measurable_snd.sub measurable_const).abs measurable_const)
    let U := Ioc a (a + u) ×ˢ {x : ℝ | |x - center| ≤ 2 * (m + u) ^ θ}
    have hEq : νₓ.restrict V = intensity.restrict U := by
      rw [← hνₓ, Measure.restrict_restrict hVm]
      congr 1
      ext p
      change ((p.1 - a ≤ u ∧ |p.2 - center| ≤ 2 * (m + u) ^ θ) ∧ p.1 ∈ Ioc a t ∧ p.2 ∈ univ) ↔
        p.1 ∈ Ioc a (a + u) ∧ |p.2 - center| ≤ 2 * (m + u) ^ θ
      constructor
      · intro hp
        exact ⟨⟨hp.2.1.1, by linarith [hp.1.1]⟩, hp.1.2⟩
      · intro hp
        exact ⟨⟨by linarith [hp.1.2], hp.2⟩,
          ⟨hp.1.1, by linarith [hp.1.2, hu.2]⟩, mem_univ _⟩
    change μ.real V ≤ _
    rw [measureReal_def, withDensity_apply _ hVm, ← ofReal_integral_eq_lintegral_ofReal
      hS.integrableOn (ae_of_all _ fun _ => abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _), hEq]
    have h := hBudget (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simpa only [add_sub_cancel_left] using h
  have hBound := SelectionInteriorSource.weighted_source_le hv (measurable_snd.sub measurable_const) hC hm
    (sub_nonneg.mpr hat) hθ hc hq hB hbq hV hSupp hb hf hf₀ hfl
  have hEq : (∫ p, f p ∂μ) = ∫ p, A p ∂νₓ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hS.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hTime] with p hp
    rw [smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    by_cases htτ : p.1 ≤ τ
    · rw [show f p = C p / M p.1 from if_pos ⟨hp, htτ⟩,
        show C p = χ p.1 p.2 from if_pos hp, show A p = _ from if_pos htτ]
      ring
    · rw [show f p = 0 from if_neg (fun hh => htτ hh.2),
        show A p = 0 from if_neg htτ, mul_zero]
  exact hEq ▸ hBound

end SBM
