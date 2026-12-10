import SBM.PredictableDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace SBM

private theorem integral_abs_mul_L2_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (u v : Lp ℝ 2 μ) :
    (∫ y, |u y * v y| ∂μ) ≤ ‖u‖ * ‖v‖ := by
  let A := (Lp.memLp u).norm.toLp (fun y => ‖u y‖)
  let B := (Lp.memLp v).norm.toLp (fun y => ‖v y‖)
  have hA : ‖A‖ = ‖u‖ := by
    unfold A
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  have hB : ‖B‖ = ‖v‖ := by
    unfold B
    rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  calc
    _ = ⟪A, B⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(Lp.memLp u).norm.coeFn_toLp, (Lp.memLp v).norm.coeFn_toLp] with y hu hv
      change |u y * v y| = B y * A y
      rw [hu, hv, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    _ ≤ _ := by rw [← hA, ← hB]; exact real_inner_le_norm _ _

private theorem integrable_product_L2_sections {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y}
    [SFinite ν] [SFinite μ] (G : X → Lp ℝ 2 μ) (hG : Integrable G ν)
    (f : X × Y → ℝ) (hfm : AEStronglyMeasurable f (ν.prod μ))
    (hf : ∀ᵐ x ∂ν, (G x : Y → ℝ) =ᵐ[μ] fun y => f (x, y))
    (h : Lp ℝ 2 μ) : Integrable (fun z => h z.2 * f z) (ν.prod μ) := by
  let w : X × Y → ℝ := fun z => h z.2 * f z
  have hm : AEStronglyMeasurable w (ν.prod μ) :=
    (Lp.aestronglyMeasurable h).comp_snd.mul hfm
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [hf] with x hx
    refine (L2.integrable_inner (𝕜 := ℝ) h (G x)).congr ?_
    filter_upwards [hx] with y hy
    change (G x y) * h y = h y * f (x, y)
    rw [hy, mul_comm]
  · apply (hG.norm.const_mul ‖h‖).mono' hm.norm.integral_prod_right'
    filter_upwards [hf] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    calc
      _ = ∫ y, |h y * G x y| ∂μ := by
        apply integral_congr_ae
        filter_upwards [hx] with y hy
        simp only [w, Real.norm_eq_abs, hy]
      _ ≤ _ := integral_abs_mul_L2_le h (G x)

/-- Identifying a Bochner integral in L² from jointly represented sections.
Joint measurability and the Bochner norm bound permit scalar Fubini
against every L² test function. -/
theorem lpTwo_integral_eq_of_representatives {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y}
    [SFinite ν] [SFinite μ] (G : X → Lp ℝ 2 μ) (hG : Integrable G ν)
    (f : X × Y → ℝ) (hfm : AEStronglyMeasurable f (ν.prod μ))
    (hf : ∀ᵐ x ∂ν, (G x : Y → ℝ) =ᵐ[μ] fun y => f (x, y))
    (ha : MemLp (fun y => ∫ x, f (x, y) ∂ν) 2 μ) :
    (∫ x, G x ∂ν) = ha.toLp (fun y => ∫ x, f (x, y) ∂ν) := by
  apply ext_inner_left ℝ
  intro h
  let T := innerSL ℝ h
  have hpair := integrable_product_L2_sections G hG f hfm hf h
  calc
    _ = ∫ x, ⟪h, G x⟫_ℝ ∂ν := (T.integral_comp_comm hG).symm
    _ = ∫ x, ∫ y, h y * f (x, y) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hx] with y hy
      change (G x y) * h y = h y * f (x, y)
      rw [hy, mul_comm]
    _ = ∫ y, ∫ x, h y * f (x, y) ∂ν ∂μ :=
      (integral_prod _ hpair).symm.trans (integral_prod_symm _ hpair)
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ha.coeFn_toLp] with y hy
      rw [integral_const_mul]
      change h y * (∫ x, f (x, y) ∂ν) =
        (ha.toLp (fun y => ∫ x, f (x, y) ∂ν) y) * h y
      rw [hy, mul_comm]

/-- A jointly measurable representative of a Bochner-integrable L²
family is integrable on the product with a finite base measure. -/
theorem integrable_of_lpTwo_representatives {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y}
    [SFinite ν] [IsFiniteMeasure μ] (G : X → Lp ℝ 2 μ) (hG : Integrable G ν)
    (f : X × Y → ℝ) (hfm : AEStronglyMeasurable f (ν.prod μ))
    (hf : ∀ᵐ x ∂ν, (G x : Y → ℝ) =ᵐ[μ] fun y => f (x, y)) :
    Integrable f (ν.prod μ) := by
  let h₁ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)
  have hprod₁ := integrable_product_L2_sections G hG f hfm hf h₁
  have hh₁ : (h₁ : Y → ℝ) =ᵐ[μ] (1 : Y → ℝ) := by
    refine (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (c := (1 : ℝ))
      (hs := MeasurableSet.univ) (hμs := measure_ne_top μ Set.univ)).mono ?_
    intro y hy
    exact hy.trans (Set.indicator_of_mem (Set.mem_univ y) _)
  apply hprod₁.congr
  filter_upwards [hh₁.comp_tendsto (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).tendsto_ae] with p hp
  rw [show h₁ p.2 = 1 from hp, one_mul]

/-- Over a finite base measure, a Bochner L² integral equals the
pointwise parameter integral of jointly measurable representatives. -/
theorem coeFn_lpTwo_integral_of_representatives {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y}
    [SFinite ν] [IsFiniteMeasure μ] (G : X → Lp ℝ 2 μ) (hG : Integrable G ν)
    (f : X × Y → ℝ) (hfm : AEStronglyMeasurable f (ν.prod μ))
    (hf : ∀ᵐ x ∂ν, (G x : Y → ℝ) =ᵐ[μ] fun y => f (x, y)) :
    ((∫ x, G x ∂ν : Lp ℝ 2 μ) : Y → ℝ) =ᵐ[μ] fun y => ∫ x, f (x, y) ∂ν := by
  let J : Lp ℝ 2 μ := ∫ x, G x ∂ν
  have hfI := integrable_of_lpTwo_representatives G hG f hfm hf
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp J).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hfI.integral_prod_right ?_
  intro S hS _
  let h := indicatorConstLp 2 hS (measure_ne_top μ S) (1 : ℝ)
  have hh : (h : Y → ℝ) =ᵐ[μ] S.indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  have hp := integrable_product_L2_sections G hG f hfm hf h
  have hInt : ⟪h, J⟫_ℝ = ∫ y, h y * ∫ x, f (x, y) ∂ν ∂μ := by
    let T := innerSL ℝ h
    calc
      _ = ∫ x, ⟪h, G x⟫_ℝ ∂ν := (T.integral_comp_comm hG).symm
      _ = ∫ x, ∫ y, h y * f (x, y) ∂μ ∂ν := by
        apply integral_congr_ae
        filter_upwards [hf] with x hx
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hx] with y hy
        change G x y * h y = h y * f (x, y)
        rw [hy, mul_comm]
      _ = ∫ y, ∫ x, h y * f (x, y) ∂ν ∂μ :=
        (integral_prod _ hp).symm.trans (integral_prod_symm _ hp)
      _ = _ := by simp only [integral_const_mul]
  have hRestr (H : Y → ℝ) : (∫ y, h y * H y ∂μ) = ∫ y in S, H y ∂μ := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [hh] with y hy
    by_cases hz : y ∈ S <;> simp [hy, hz]
  rw [hRestr] at hInt
  rw [← hInt, L2.inner_def, ← hRestr (J : Y → ℝ)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => mul_comm _ _

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] {F : StochasticBasis Ω P}

/-- The Walsh operator acting on its closed domain of predictable
L² integrands as a continuous linear isometry. -/
noncomputable def WhiteNoise.walshLinearIsometry (W : WhiteNoise F) :
    W.walshOperator.domain →ₗᵢ[ℝ] Lp ℝ 2 P :=
  { W.walshOperator.toFun with norm_map' := W.norm_walshOperator }

/-- The integration-domain element associated with a predictable Walsh
integrand. -/
noncomputable def WhiteNoise.walshDomainElement (W : WhiteNoise F) (g : PredictableL2 F) :
    W.walshOperator.domain :=
  ⟨g.squareIntegrable.toLp g.val, W.predictable_mem_domain g⟩

theorem WhiteNoise.walshLinearIsometry_domainElement (W : WhiteNoise F) (g : PredictableL2 F) :
    W.walshLinearIsometry (W.walshDomainElement g) = W.walshIntegral.integral g :=
  W.eq_walshIntegral_of_graph_mem g _ (W.walshOperator.mem_graph (W.walshDomainElement g))

/-- Stochastic Fubini in L² for a Bochner-integrable family of predictable
Walsh integrands. -/
theorem WhiteNoise.walshLinearIsometry_integral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (W : WhiteNoise F) (G : X → W.walshOperator.domain) (hG : Integrable G ν) :
    W.walshLinearIsometry (∫ x, G x ∂ν) = ∫ x, W.walshLinearIsometry (G x) ∂ν := by
  letI : CompleteSpace W.walshOperator.domain := W.isClosed_walshOperator_domain.completeSpace_coe
  exact (W.walshLinearIsometry.toContinuousLinearMap.integral_comp_comm hG).symm

/-- The Walsh integral commutes with a deterministic parameter integral
when the sections form a Bochner-integrable L² family and agree with
a joint representative to which scalar Fubini applies. -/
theorem WhiteNoise.walshIntegral_parameter_integral {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [SFinite ν] (W : WhiteNoise F)
    (G : X → PredictableL2 F)
    (hG : Integrable (fun x => W.walshDomainElement (G x)) ν)
    (f : X × (Ω × SpaceTime) → ℝ)
    (hfm : AEStronglyMeasurable f (ν.prod (noiseProductMeasure P)))
    (hf : ∀ᵐ x ∂ν, (G x).val =ᵐ[noiseProductMeasure P] fun z => f (x, z))
    (g : PredictableL2 F) (hg : g.val = fun z => ∫ x, f (x, z) ∂ν) :
    W.walshIntegral.integral g = ∫ x, W.walshIntegral.integral (G x) ∂ν := by
  let D := W.walshOperator.domain
  letI : CompleteSpace D := W.isClosed_walshOperator_domain.completeSpace_coe
  letI : SFinite (noiseProductMeasure P) := by unfold noiseProductMeasure; infer_instance
  let U : X → D := fun x => W.walshDomainElement (G x)
  let J : D →L[ℝ] Lp ℝ 2 (noiseProductMeasure P) := D.subtypeL
  have hval : J (∫ x, U x ∂ν) = g.squareIntegrable.toLp g.val := by
    rw [← J.integral_comp_comm hG]
    have hsections : ∀ᵐ x ∂ν, (J (U x) : Ω × SpaceTime → ℝ) =ᵐ[noiseProductMeasure P]
        fun z => f (x, z) :=
      hf.mono fun x hx => ((G x).squareIntegrable.coeFn_toLp).trans hx
    have hLp : MemLp (fun z => ∫ x, f (x, z) ∂ν) 2 (noiseProductMeasure P) := hg ▸ g.squareIntegrable
    have heq := lpTwo_integral_eq_of_representatives (fun x => J (U x))
      (J.integrable_comp hG) f hfm hsections hLp
    exact heq.trans (hLp.toLp_congr g.squareIntegrable (EventuallyEq.of_eq hg.symm))
  have hdom : (∫ x, U x ∂ν) = W.walshDomainElement g := Subtype.ext hval
  calc
    _ = W.walshLinearIsometry (∫ x, U x ∂ν) := by
      rw [hdom, W.walshLinearIsometry_domainElement]
    _ = _ := by
      rw [W.walshLinearIsometry_integral U hG]
      simp_rw [U, W.walshLinearIsometry_domainElement]

end SBM
