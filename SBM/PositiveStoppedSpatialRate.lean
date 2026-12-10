import SBM.StoppedSpatialPrimitive
import SBM.StoppedInteriorRate
import Mathlib.Probability.Process.Stopping

open Filter MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Spatial absolute variation of a stopped drift has adapted slices
and an integrable time rate. It bounds the original signed primitive. -/
theorem stopped_abs_spatial_rate_bound
    (F : Filtration ℝ mΩ) {τ : Ω → ℝ} (hτ : IsStoppingTime F τ)
    {a t : ℝ} (hat : a ≤ t) {E : Set Ω} (hEP : P E ≠ 0)
    {f : Ω × SpaceTime → ℝ} (hfm : Measurable f)
    (hSlice : ∀ r ∈ Ioc a t, Measurable[(F r).prod (borel ℝ)] (fun z : Ω × ℝ => f (z.1,r,z.2)))
    (hI : Integrable f (P.prod ((volume.restrict (Ioc a t)).prod volume))) :
    let P₀ := P[|E]
    let ν := volume.restrict (Ioc a t)
    let R (r : ℝ) (ω : Ω) := if r ≤ τ ω then ∫ x, |f (ω,r,x)| else 0
    Measurable (fun z : Ω × ℝ => R z.2 z.1) ∧
    (∀ r ∈ Ioc a t, Measurable[F r] (R r)) ∧ (∀ r ω, 0 ≤ R r ω) ∧
    Integrable (fun z : Ω × ℝ => R z.2 z.1) (P₀.prod ν) ∧
      (∫ ω, (∫ r in a..t, if r ≤ τ ω then ∫ x, f (ω,r,x) else 0) ∂P₀) ≤
      ∫ ω, (∫ r in Ioc a t, R r ω) ∂P₀ := by
  intro P₀ ν R
  let Z (z : Ω × SpaceTime) := if z.2.1 ≤ τ z.1 then |f z| else 0
  let hτm := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hZm : Measurable Z := Measurable.ite
    (measurableSet_le (measurable_fst.comp measurable_snd) (hτm.comp measurable_fst))
    hfm.abs measurable_const
  have hZi : Integrable Z (P.prod (ν.prod volume)) := by
    refine hI.abs.mono' hZm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases hp : p.2.1 ≤ τ p.1
    · rw [show Z p = _ from if_pos hp, Real.norm_of_nonneg (abs_nonneg _)]
    · rw [show Z p = 0 from if_neg hp, norm_zero]
      exact abs_nonneg _
  have hZi' : Integrable (fun z : (Ω × ℝ) × ℝ => Z (z.1.1,z.1.2,z.2))
      ((P.prod ν).prod volume) :=
    (measurePreserving_prodAssoc (μa := P) (μb := ν) (μc := (volume : Measure ℝ))).integrable_comp_of_integrable hZi
  have hEq (p : Ω × ℝ) : (∫ x, Z (p.1,p.2,x)) = R p.2 p.1 := by
    by_cases hp : p.2 ≤ τ p.1
    · rw [show R p.2 p.1 = _ from if_pos hp]
      exact integral_congr_ae (ae_of_all _ fun x => if_pos hp)
    · rw [show R p.2 p.1 = 0 from if_neg hp,
        show (fun x => Z (p.1,p.2,x)) = fun _ => 0 from funext fun _ => if_neg hp, integral_zero]
  have hR : Integrable (fun z : Ω × ℝ => R z.2 z.1) (P.prod ν) :=
    hZi'.integral_prod_left.congr (ae_of_all _ hEq)
  have hCond := integrable_cond_initial_event_prod (X := ℝ) (ν := ν) hEP hR
  have hR₀ (r : ℝ) (ω : Ω) : 0 ≤ R r ω := by
    by_cases h : r ≤ τ ω
    · rw [show R r ω = _ from if_pos h]
      exact integral_nonneg fun _ => abs_nonneg _
    · rw [show R r ω = 0 from if_neg h]
  have hRmeas : Measurable (fun z : Ω × ℝ => R z.2 z.1) := by
    have hg : Measurable (fun z : (Ω × ℝ) × ℝ => Z (z.1.1,z.1.2,z.2)) :=
      hZm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have he : (fun z : Ω × ℝ => R z.2 z.1) = fun z => ∫ x, Z (z.1,z.2,x) :=
      funext fun z => (hEq z).symm
    rw [he]
    exact hg.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hRmeas, ?_, hR₀, hCond, ?_⟩
  · intro r hr
    have hMeas : Measurable[F r] (fun ω => ∫ x, |f (ω,r,x)|) := by
      letI : MeasurableSpace Ω := F r
      exact (hSlice r hr).abs.stronglyMeasurable.integral_prod_right'.measurable
    exact Measurable.ite (hτ.measurableSet_ge r) hMeas measurable_const
  let H (ω : Ω) := ∫ r in a..t, if r ≤ τ ω then ∫ x, f (ω,r,x) else 0
  have hH : Integrable H P₀ := integrable_stopped_spatial_primitive hat hτm hEP hI
  have hAc : P₀ ≪ P := cond_absolutelyContinuous
  apply integral_mono_ae hH hCond.integral_prod_left
  filter_upwards [hAc.ae_le hI.prod_right_ae, hCond.prod_right_ae] with ω hw hr
  change H ω ≤ ∫ r, R r ω ∂ν
  rw [show H ω = ∫ r in a..t, if r ≤ τ ω then ∫ x, f (ω,r,x) else 0 from rfl,
    intervalIntegral.integral_of_le hat]
  have hInt : Integrable (fun r => if r ≤ τ ω then ∫ x, f (ω,r,x) else 0) ν :=
    hw.integral_prod_left.indicator measurableSet_Iic
  apply integral_mono_ae hInt hr
  filter_upwards [hw.prod_right_ae] with r hfr
  by_cases h : r ≤ τ ω
  · rw [if_pos h, show R r ω = _ from if_pos h]
    exact integral_mono hfr hfr.abs (fun _ => le_abs_self _)
  · rw [if_neg h, show R r ω = 0 from if_neg h]

end SBM
