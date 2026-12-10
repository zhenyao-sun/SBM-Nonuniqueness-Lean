import SBM.FrozenInitialConditioning

open Filter MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A jointly integrable spatial drift remains integrable after
pathwise stopping and testing on the initial event. -/
theorem integrable_stopped_spatial_primitive {a T : ℝ} (haT : a ≤ T)
    {τ : Ω → ℝ} (hτ : Measurable τ)
    {E : Set Ω} (hE : P E ≠ 0)
    {f : Ω × (ℝ × ℝ) → ℝ}
    (hI : Integrable f (P.prod ((volume.restrict (Ioc a T)).prod volume))) :
    Integrable (fun ω => ∫ r in a..T, if r ≤ τ ω then ∫ x, f (ω, r, x) else 0) (P[|E]) := by
  let ν := volume.restrict (Ioc a T)
  have hS : MeasurableSet {z : Ω × (ℝ × ℝ) | z.2.1 ≤ τ z.1} :=
    measurableSet_le (measurable_fst.comp measurable_snd) (hτ.comp measurable_fst)
  let g := {z : Ω × (ℝ × ℝ) | z.2.1 ≤ τ z.1}.indicator f
  have hg : Integrable g (P.prod (ν.prod volume)) := hI.indicator hS
  apply integrable_cond_initial_event hE
  refine hg.integral_prod_left.congr ?_
  filter_upwards [hg.prod_right_ae] with ω hw
  change (∫ z, g (ω, z) ∂ν.prod volume) = _
  rw [integral_prod _ hw, intervalIntegral.integral_of_le haT]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    change (∫ x, g (ω, r, x)) = if r ≤ τ ω then ∫ x, f (ω, r, x) else 0
    by_cases h : r ≤ τ ω
    · rw [if_pos h]
      apply integral_congr_ae
      exact ae_of_all _ fun x => indicator_of_mem
        (show (ω, r, x) ∈ {z : Ω × (ℝ × ℝ) | z.2.1 ≤ τ z.1} from h) _
    · rw [if_neg h]
      have he : (fun x => g (ω, r, x)) = 0 :=
        funext fun x => indicator_of_notMem
          (show (ω, r, x) ∉ {z : Ω × (ℝ × ℝ) | z.2.1 ≤ τ z.1} from h) _
      rw [he]
      change (∫ x : ℝ, (0 : ℝ)) = 0
      exact integral_zero _ _

/-- Splitting a stopped spatial drift into its source and generator
terms commutes with its time primitive. -/
theorem stopped_spatial_primitive_add {a T : ℝ} (haT : a ≤ T)
    {τ : Ω → ℝ} (hτ : Measurable τ)
    {f g : Ω × (ℝ × ℝ) → ℝ}
    (hf : Integrable f (P.prod ((volume.restrict (Ioc a T)).prod volume)))
    (hg : Integrable g (P.prod ((volume.restrict (Ioc a T)).prod volume))) :
    ∀ᵐ ω ∂P,
      (∫ r in a..T, if r ≤ τ ω then ∫ x, f (ω, r, x) + g (ω, r, x) else 0) =
        (∫ r in a..T, if r ≤ τ ω then ∫ x, f (ω, r, x) else 0) +
        ∫ r in a..T, if r ≤ τ ω then ∫ x, g (ω, r, x) else 0 := by
  filter_upwards [hf.prod_right_ae, hg.prod_right_ae] with ω hfω hgω
  let ν := volume.restrict (Ioc a T)
  let F (r : ℝ) := if r ≤ τ ω then ∫ x, f (ω, r, x) else 0
  let G (r : ℝ) := if r ≤ τ ω then ∫ x, g (ω, r, x) else 0
  let U := Iic (τ ω)
  have hF : Integrable F ν := hfω.integral_prod_left.indicator measurableSet_Iic
  have hG : Integrable G ν := hgω.integral_prod_left.indicator measurableSet_Iic
  change (∫ r in a..T, if r ≤ τ ω then ∫ x, f (ω, r, x) + g (ω, r, x) else 0) =
    (∫ r in a..T, F r) + ∫ r in a..T, G r
  simp only [intervalIntegral.integral_of_le haT]
  rw [← integral_add hF hG]
  apply integral_congr_ae
  filter_upwards [hfω.prod_right_ae, hgω.prod_right_ae] with r hfr hgr
  by_cases h : r ≤ τ ω
  · simp [F, G, h, integral_add hfr hgr]
  · simp [F, G, h]

end SBM
