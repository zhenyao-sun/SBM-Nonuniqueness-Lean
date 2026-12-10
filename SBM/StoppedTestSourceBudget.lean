import SBM.WalshCrossRate

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

/-- A pathwise bound on the integrated source variation gives
integrability of the stopped tested source under any finite law
dominated by the reference law. -/
theorem integrable_stopped_source_of_path_budget
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hQP : Q ≪ P) {a H B L : ℝ} (ha : 0 ≤ a) (haH : a ≤ H)
    (hB : 0 ≤ B)
    {τ : Ω → ℝ} (hτ : Measurable τ)
    (S : Field Ω) (hS : Measurable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2))
    (hSI : Integrable (fun z : Ω × SpaceTime => S z.1 z.2.1 z.2.2) (P.prod intensity))
    (hBudget : ∀ᵐ ω ∂Q, (∫ p in Ioc a H ×ˢ (univ : Set ℝ), |S ω p.1 p.2| ∂intensity) ≤ L)
    (ψ : ℝ → ℝ → ℝ) (hψ : Measurable (fun p : SpaceTime => ψ p.1 p.2))
    (hψB : ∀ r x, |ψ r x| ≤ B) :
    let V (ω : Ω) := ∫ r in a..H, if r ≤ τ ω then ∫ x, ψ r x * S ω r x else 0
    Integrable V Q ∧ (∀ᵐ ω ∂Q, |V ω| ≤ B * L) := by
  intro V
  let ν := (volume : Measure ℝ).restrict (Ioc a H)
  let X (z : Ω × SpaceTime) := if z.2.1 ≤ τ z.1 then ψ z.2.1 z.2.2 * S z.1 z.2.1 z.2.2 else 0
  have hXm : Measurable X :=
    Measurable.ite (measurableSet_le measurable_snd.fst (hτ.comp measurable_fst))
      ((hψ.comp measurable_snd).mul hS) measurable_const
  have hμ : intensity.restrict (Ioc a H ×ˢ (univ : Set ℝ)) = ν.prod volume := by
    rw [intensity_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr]
    exact fun _ ht => ha.trans_lt ht.1
  have hF : Measurable (fun ω => ∫ z, X (ω, z) ∂ν.prod volume) :=
    hXm.stronglyMeasurable.integral_prod_right'.measurable
  have hXI (ω : Ω) (hω : Integrable (fun p : SpaceTime => S ω p.1 p.2) intensity) :
      Integrable (fun z => X (ω, z)) (ν.prod volume) := by
    have hs := hω.integrableOn (s := Ioc a H ×ˢ (univ : Set ℝ))
    rw [IntegrableOn, hμ] at hs
    apply (hs.abs.const_mul B).mono'
      (hXm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖X (ω, z)‖ ≤ B * |S ω z.1 z.2|
      by_cases hz : z.1 ≤ τ ω
      · simp only [X, if_pos hz, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hψB z.1 z.2) (abs_nonneg _)
      · simp only [X, if_neg hz, norm_zero]
        exact mul_nonneg hB (abs_nonneg _)
  have he : (fun ω => ∫ z, X (ω, z) ∂ν.prod volume) =ᵐ[Q]
      fun ω => ∫ r in a..H, if r ≤ τ ω then ∫ x, ψ r x * S ω r x else 0 := by
    filter_upwards [hQP.ae_le hSI.prod_right_ae] with ω hω
    rw [integral_prod _ (hXI ω hω), intervalIntegral.integral_of_le haH]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      change (∫ x, X (ω, r, x)) = _
      by_cases hr : r ≤ τ ω <;> simp [X, hr]
  have hBound : ∀ᵐ ω ∂Q, ‖∫ z, X (ω, z) ∂ν.prod volume‖ ≤ B * L := by
    filter_upwards [hQP.ae_le hSI.prod_right_ae, hBudget] with ω hω hb
    have hs := hω.integrableOn (s := Ioc a H ×ˢ (univ : Set ℝ))
    rw [IntegrableOn, hμ] at hs
    rw [Real.norm_eq_abs]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hXI ω hω).abs (hs.abs.const_mul B) ?_).trans ?_)
    · intro z
      by_cases hz : z.1 ≤ τ ω
      · simp only [X, if_pos hz, abs_mul]
        exact mul_le_mul_of_nonneg_right (hψB z.1 z.2) (abs_nonneg _)
      · simp only [X, if_neg hz, abs_zero]
        exact mul_nonneg hB (abs_nonneg _)
    · rw [integral_const_mul, ← hμ]
      exact mul_le_mul_of_nonneg_left hb hB
  refine ⟨((integrable_const (B * L)).mono' hF.aestronglyMeasurable hBound).congr he, ?_⟩
  filter_upwards [he, hBound] with ω h hB
  change |∫ r in a..H, if r ≤ τ ω then ∫ x, ψ r x * S ω r x else 0| ≤ B * L
  rw [← h, ← Real.norm_eq_abs]
  exact hB

end SBM
