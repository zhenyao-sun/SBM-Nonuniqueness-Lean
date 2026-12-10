import SBM.StoppedInteriorSourceBudget
import SBM.FrozenInitialConditioning

open Filter MeasureTheory Set

namespace SBM

open private intensity_restrict_interval from SBM.WalshCrossRate

/-- Pass the dyadic normalized source budget to the selected law and
identify it with the integrable time rate of the actual stopped source. -/
theorem normalized_stopped_interior_source_le
    {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    {m a t θ b q B c L center : ℝ} (hm : 0 < m) (ha : 0 ≤ a) (hat : a ≤ t) (hθ : 0 ≤ θ)
    (hc : 0 < c) (hq : 0 ≤ q) (hB : 0 ≤ B) (hbq : 0 < b - q)
    {S : Field Ω} (hSm : Measurable (fun p : Ω × SpaceTime => S p.1 p.2.1 p.2.2))
    (hSi : Integrable (fun p : Ω × SpaceTime => S p.1 p.2.1 p.2.2) (P.prod intensity))
    {χ : ℝ → ℝ → ℝ} (hχ : Measurable (fun p : SpaceTime => χ p.1 p.2))
    (hχB : ∀ r x, 0 ≤ χ r x ∧ χ r x ≤ 1)
    (hχSupp : ∀ r ∈ Icc a t, ∀ x, χ r x ≠ 0 → |x - center| ≤ 2 * (m + (r - a)) ^ θ)
    (hBudget : ∀ᵐ ω ∂Q, ∀ r ∈ Icc a t,
      (∫ p in Ioc a r ×ˢ {x : ℝ | |x - center| ≤ 2 * (m + (r - a)) ^ θ}, |S ω p.1 p.2| ∂intensity) ≤
        B * (m + (r - a)) ^ b)
    (hTotal : ∀ᵐ ω ∂Q, (∫ p in Ioc a t ×ˢ (univ : Set ℝ), |S ω p.1 p.2| ∂intensity) ≤ L)
    {τ : Ω → ℝ} (hτ : Measurable τ) {M : ℝ → Ω → ℝ}
    (hM : Measurable (fun p : Ω × ℝ => M p.2 p.1))
    (hFloor : ∀ᵐ ω ∂Q, ∀ r ∈ Ioc a t, r ≤ τ ω → c * (m + (r - a)) ^ q ≤ M r ω) :
    let ν := volume.restrict (Ioc a t)
    let F (p : Ω × ℝ) := if p.2 ≤ τ p.1 then (∫ x, χ p.2 x * |S p.1 p.2 x|) / M p.2 p.1 else 0
    Integrable F (Q.prod ν) ∧
    (∫ p, F p ∂Q.prod ν) ≤
      (B * 2 ^ q / (c * (1 - (1 / 2 : ℝ) ^ (b - q)))) * (m + (t - a)) ^ (b - q) := by
  intro ν F
  let Λ := ν.prod (volume : Measure ℝ)
  have hΛ : intensity.restrict (Ioc a t ×ˢ (univ : Set ℝ)) = Λ :=
    intensity_restrict_interval ha
  have hQ : ∀ᵐ ω ∂Q, Integrable (fun p : SpaceTime => S ω p.1 p.2) intensity :=
    hQP.ae_le hSi.prod_right_ae
  let A (z : Ω × SpaceTime) :=
    if z.2.1 ≤ τ z.1 then χ z.2.1 z.2.2 * |S z.1 z.2.1 z.2.2| / M z.2.1 z.1 else 0
  have hAm : Measurable A := Measurable.ite
    (measurableSet_le (measurable_fst.comp measurable_snd) (hτ.comp measurable_fst))
    (((hχ.comp measurable_snd).mul hSm.abs).div
      (hM.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))) measurable_const
  have hTime : ∀ᵐ p ∂Λ, p.1 ∈ Ioc a t :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr => ae_of_all _ fun _ => hr)
  let K := (c * m ^ q)⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hDom (ω : Ω) (hf : ∀ r ∈ Ioc a t, r ≤ τ ω → c * (m + (r - a)) ^ q ≤ M r ω) :
      ∀ᵐ p ∂Λ, 0 ≤ A (ω, p) ∧ A (ω, p) ≤ K * |S ω p.1 p.2| := by
    filter_upwards [hTime] with p hp
    by_cases h : p.1 ≤ τ ω
    · have hClock : m ≤ m + (p.1 - a) := le_add_of_nonneg_right (sub_nonneg.mpr hp.1.le)
      have hLower := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hm.le hClock hq) hc.le).trans (hf _ hp h)
      have hPos : 0 < c * m ^ q := mul_pos hc (Real.rpow_pos_of_pos hm _)
      rw [show A (ω, p) = _ from if_pos h]
      refine ⟨div_nonneg (mul_nonneg (hχB _ _).1 (abs_nonneg _)) (hPos.trans_le hLower).le, ?_⟩
      calc
        _ ≤ |S ω p.1 p.2| / M p.1 ω :=
          div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (hχB _ _).2)
            (hPos.trans_le hLower).le
        _ ≤ |S ω p.1 p.2| / (c * m ^ q) := div_le_div_of_nonneg_left (abs_nonneg _) hPos hLower
        _ = _ := by dsimp [K]; ring
    · rw [show A (ω, p) = 0 from if_neg h]
      exact ⟨le_rfl, mul_nonneg hK (abs_nonneg _)⟩
  have hInt : ∀ᵐ ω ∂Q, Integrable (fun p => A (ω, p)) Λ ∧
      (∫ p, ‖A (ω, p)‖ ∂Λ) ≤ K * L := by
    filter_upwards [hQ, hFloor, hTotal] with ω hi hf ht
    have hs : Integrable (fun p : SpaceTime => |S ω p.1 p.2|) Λ := hΛ ▸ hi.abs.integrableOn
    have hp : ∀ᵐ p ∂Λ, ‖A (ω, p)‖ ≤ K * |S ω p.1 p.2| := (hDom ω hf).mono fun _ h =>
      (Real.norm_of_nonneg h.1).trans_le h.2
    have hAi := (hs.const_mul K).mono' (hAm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hp
    refine ⟨hAi, (integral_mono_ae hAi.norm (hs.const_mul K) hp).trans ?_⟩
    rw [integral_const_mul, ← hΛ]
    exact mul_le_mul_of_nonneg_left ht hK
  have hAI : Integrable A (Q.prod Λ) :=
    (integrable_prod_iff hAm.aestronglyMeasurable).2
      ⟨hInt.mono (fun _ h => h.1), (integrable_const (K * L)).mono'
        hAm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (hInt.mono fun _ h => (Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).trans_le h.2)⟩
  have hAI' : Integrable (fun z : (Ω × ℝ) × ℝ => A (z.1.1, z.1.2, z.2))
      ((Q.prod ν).prod volume) :=
    (measurePreserving_prodAssoc (μa := Q) (μb := ν) (μc := (volume : Measure ℝ))).integrable_comp_of_integrable hAI
  have hAe : (fun p => ∫ x, A (p.1, p.2, x)) =ᵐ[Q.prod ν] F := ae_of_all _ fun p => by
    by_cases h : p.2 ≤ τ p.1
    · rw [show F p = _ from if_pos h, ← integral_div]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => if_pos h
    · rw [show F p = 0 from if_neg h]
      change (∫ x, A (p.1, p.2, x)) = 0
      rw [show (fun x => A (p.1, p.2, x)) = (fun _ => 0) from funext fun _ => if_neg h, integral_zero]
  refine ⟨hAI'.integral_prod_left.congr hAe, ?_⟩
  rw [← integral_congr_ae hAe, ← integral_prod _ hAI']
  have hEq : (∫ z : (Ω × ℝ) × ℝ, A (z.1.1, z.1.2, z.2) ∂(Q.prod ν).prod volume) =
      ∫ z, A z ∂Q.prod Λ :=
    (measurePreserving_prodAssoc (μa := Q) (μb := ν) (μc := (volume : Measure ℝ))).integral_comp
      (MeasurableEquiv.prodAssoc : ((Ω × ℝ) × ℝ) ≃ᵐ Ω × ℝ × ℝ).measurableEmbedding A
  rw [hEq, integral_prod _ hAI]
  have hAE : ∀ᵐ ω ∂Q, (∫ p, A (ω, p) ∂Λ) ≤
      (B * 2 ^ q / (c * (1 - (1 / 2 : ℝ) ^ (b - q)))) * (m + (t - a)) ^ (b - q) := by
    filter_upwards [hQ, hFloor, hBudget] with ω hi hf hb
    have hMo : Measurable (fun r => M r ω) := hM.comp (measurable_const.prodMk measurable_id)
    exact stopped_normalized_source_path_le hm ha hat hθ hc hq hB hbq hi hχ hχB hχSupp hb hMo hf
  have h := integral_mono_ae hAI.integral_prod_left (integrable_const _) hAE
  simpa only [integral_const, measureReal_univ_eq_one, one_smul] using h

end SBM
