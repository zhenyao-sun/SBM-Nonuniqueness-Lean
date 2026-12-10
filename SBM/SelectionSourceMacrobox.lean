import SBM.SelectionOccupationMoments
import SBM.SelectionSignedSourceMass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set
open scoped ENNReal

namespace SBM.SelectionSourceMacrobox

open SBM.SelectionOccupationMoments SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

/-- The archived unit-time weighted source measure. -/
noncomputable def sourceMeasure (w : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.withDensity fun y => ENNReal.ofReal (w y))

/-- The box where the positive initial mass gives a uniform lower mean. -/
def occupationWindow : Set (ℝ × ℝ) := Icc (1 / 2 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

theorem spatial_weight_mass {w : ℝ → ℝ} (hw : Integrable w) (hw₀ : ∀ y, 0 ≤ w y)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (volume.withDensity fun y => ENNReal.ofReal (w y)) B = ENNReal.ofReal (∫ y in B, w y) := by
  rw [withDensity_apply _ hB, ofReal_integral_eq_lintegral_ofReal hw.integrableOn
    (ae_of_all _ hw₀)]

theorem sourceMeasure_finite {w : ℝ → ℝ} (hw : Integrable w) (hw₀ : ∀ y, 0 ≤ w y) :
    IsFiniteMeasure (sourceMeasure w) := by
  constructor
  rw [sourceMeasure, ← univ_prod_univ, Measure.prod_prod, spatial_weight_mass hw hw₀ MeasurableSet.univ]
  simp

theorem sourceMeasure_univ {w : ℝ → ℝ} (hw : Integrable w) (hw₀ : ∀ y, 0 ≤ w y) :
    (sourceMeasure w).real univ = ∫ y, w y := by
  rw [measureReal_def, sourceMeasure, ← univ_prod_univ, Measure.prod_prod,
    spatial_weight_mass hw hw₀ MeasurableSet.univ, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one, one_mul, setIntegral_univ,
    ENNReal.toReal_ofReal (integral_nonneg hw₀)]

theorem sourceMeasure_occupationWindow {w : ℝ → ℝ} (hw : Integrable w) (hw₀ : ∀ y, 0 ≤ w y) :
    (sourceMeasure w).real occupationWindow = (1 / 2) * ∫ y in Icc (-1 : ℝ) 1, w y := by
  rw [measureReal_def, sourceMeasure, occupationWindow, Measure.prod_prod,
    spatial_weight_mass hw hw₀ measurableSet_Icc,
    Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr (show Icc (1 / 2 : ℝ) 1 ⊆ Ioc 0 1
      from fun _ ht => ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2⟩), Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg hw₀)]
  norm_num

theorem occupationWindow_positive {w : ℝ → ℝ} (hw : Integrable w) (hw₀ : ∀ y, 0 ≤ w y)
    (hwpos : ∀ y ∈ Icc (-1 : ℝ) 1, 0 < w y) :
    0 < (sourceMeasure w).real occupationWindow := by
  rw [sourceMeasure_occupationWindow hw hw₀]
  apply mul_pos (by norm_num)
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hw₀) hw.integrableOn).2 ?_
  have h : Function.support w ∩ Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 :=
    inter_eq_right.mpr fun y hy => (hwpos y hy).ne'
  rw [h, Real.volume_Icc]
  norm_num

theorem sourceMeasure_ae_box {w : ℝ → ℝ} (hw : Integrable w) (hw₀ : ∀ y, 0 ≤ w y)
    (hsupp : ∀ y ∉ Icc (-2 : ℝ) 2, w y = 0) :
    ∀ᵐ z ∂sourceMeasure w, z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 := by
  have hfin : IsFiniteMeasure (volume.withDensity fun y => ENNReal.ofReal (w y)) := by
    constructor
    rw [spatial_weight_mass hw hw₀ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  have hy : ∀ᵐ y ∂(volume.withDensity fun y => ENNReal.ofReal (w y)), y ∈ Icc (-2 : ℝ) 2 := by
    rw [ae_iff]
    change (volume.withDensity fun y => ENNReal.ofReal (w y)) (Icc (-2 : ℝ) 2)ᶜ = 0
    rw [spatial_weight_mass hw hw₀ measurableSet_Icc.compl]
    have hzero : (∫ y in (Icc (-2 : ℝ) 2)ᶜ, w y) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy => hsupp y hy
    rw [hzero, ENNReal.ofReal_zero]
  rw [sourceMeasure, Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Icc)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hy.mono fun _ hy' => ⟨hr, hy'⟩

/-- The (r^{-1/2}) singularity has exactly integral two on the
unit time interval. -/
theorem inverse_root_time :
    Integrable (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) (volume.restrict (Ioc 0 1)) ∧
    (∫ r in Ioc (0 : ℝ) 1, r ^ (-(1 / 2 : ℝ))) = 2 := by
  refine ⟨(intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by norm_num : -1 < -(1 / 2 : ℝ))).1, ?_⟩
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
  norm_num [Real.zero_rpow]

/-- The endpoint estimates instantiate the weighted occupation lemma.
Product integrability follows from the integrable time singularity
and the one-time moments on the support of the bump. -/
theorem sourceMeasure_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : ℝ → ℝ} (hw : Integrable w) (hw₀ : ∀ y, 0 ≤ w y)
    (hsupp : ∀ y ∉ Icc (-2 : ℝ) 2, w y = 0)
    {X : Ω × (ℝ × ℝ) → ℝ} (hX : Measurable X) (hX₀ : ∀ p, 0 ≤ X p)
    {A c K ξ : ℝ} (hc : 0 < c) (hK : 0 < K) (hξ : 0 ≤ ξ) (hsmall : ξ ≤ c / 8)
    (hXi : ∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, Integrable (fun ω => X (ω, z)) μ)
    (hupper : ∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2,
      (∫ ω, X (ω, z) ∂μ) ≤ A * z.1 ^ (-(1 / 2 : ℝ)))
    (hmean : ∀ z ∈ occupationWindow, c ≤ ∫ ω, X (ω, z) ∂μ)
    (h2 : ∀ z ∈ occupationWindow, MemLp (fun ω => X (ω, z)) 2 μ)
    (hsq : ∀ z ∈ occupationWindow, (∫ ω, X (ω, z) ^ 2 ∂μ) ≤ K) :
    Integrable X (μ.prod (sourceMeasure w)) ∧
    let J := fun ω => ∫ z, SBM.regularizedCoeff ξ (X (ω, z)) ∂sourceMeasure w
    MemLp J 2 μ ∧
      (Real.sqrt (c / 2) / 2 * ((c / 2) ^ 2 / K)) *
        ((1 / 2) * ∫ y in Icc (-1 : ℝ) 1, w y) ≤ (∫ ω, J ω ∂μ) ∧
      (∫ ω, J ω ^ 2 ∂μ) ≤ 2 * A * (∫ y, w y) ^ 2 := by
  letI := sourceMeasure_finite hw hw₀
  let ν := volume.withDensity fun y => ENNReal.ofReal (w y)
  haveI : IsFiniteMeasure ν := by
    constructor
    change (volume.withDensity fun y => ENNReal.ofReal (w y)) univ < ⊤
    rw [spatial_weight_mass hw hw₀ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  have hgrid := sourceMeasure_ae_box hw hw₀ hsupp
  have hEnv : Integrable (fun z : ℝ × ℝ => A * z.1 ^ (-(1 / 2 : ℝ))) (sourceMeasure w) :=
    (inverse_root_time.1.const_mul A).comp_fst ν
  have hEnvInt : (∫ z : ℝ × ℝ, A * z.1 ^ (-(1 / 2 : ℝ)) ∂sourceMeasure w) =
      2 * A * ∫ y, w y := by
    change (∫ z : ℝ × ℝ, A * z.1 ^ (-(1 / 2 : ℝ)) ∂(volume.restrict (Ioc 0 1)).prod ν) = _
    rw [integral_prod _ hEnv]
    have hmass : (volume.withDensity fun y => ENNReal.ofReal (w y)).real univ = ∫ y, w y := by
      rw [measureReal_def, spatial_weight_mass hw hw₀ MeasurableSet.univ, setIntegral_univ,
        ENNReal.toReal_ofReal (integral_nonneg hw₀)]
    simp only [integral_const, smul_eq_mul, hmass]
    rw [integral_const_mul, integral_const_mul, inverse_root_time.2]
    ring
  have hExp : Integrable (fun z => ∫ ω, X (ω, z) ∂μ) (sourceMeasure w) :=
    hEnv.mono' hX.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (hgrid.mono fun z hz => by
        rw [Real.norm_of_nonneg (integral_nonneg fun ω => hX₀ (ω, z))]
        exact hupper z hz)
  have hXprod : Integrable X (μ.prod (sourceMeasure w)) := by
    refine (integrable_prod_iff' hX.aestronglyMeasurable).2 ⟨hgrid.mono hXi, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hX₀ _)] using hExp
  have hAvg : (∫ z, (∫ ω, X (ω, z) ∂μ) ∂sourceMeasure w) ≤ 2 * A * ∫ y, w y :=
    (integral_mono_ae hExp hEnv (hgrid.mono hupper)).trans_eq hEnvInt
  refine ⟨hXprod, ?_⟩
  have h := occupation_moments hX hX₀ hXprod (measurableSet_Icc.prod measurableSet_Icc)
    hc hK hξ hsmall hmean h2 hsq hAvg
  have hWin := sourceMeasure_occupationWindow hw hw₀
  unfold occupationWindow at hWin
  rw [sourceMeasure_univ hw hw₀, hWin] at h
  exact ⟨h.1, h.2.1, h.2.2.trans_eq (by ring)⟩

/-- Match the weighted product measure to the archived iterated
time-space integral. -/
theorem sourceMeasure_integral_eq {w : ℝ → ℝ} (hwm : Measurable w) (hw₀ : ∀ y, 0 ≤ w y)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f (sourceMeasure w)) :
    (∫ z, f z ∂sourceMeasure w) = ∫ r in (0 : ℝ)..1, ∫ y, w y * f (r, y) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change (∫ z, f z ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod
    (volume.withDensity fun y => ENNReal.ofReal (w y))) = _
  rw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards with r
  have hw' : Measurable (fun y => ENNReal.ofReal (w y)) :=
    ENNReal.continuous_ofReal.measurable.comp hwm
  rw [integral_withDensity_eq_integral_toReal_smul hw' (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [ENNReal.toReal_ofReal (hw₀ y), smul_eq_mul])

/-- Identify the occupation random variable with the original-scale
normalized source. The needed slice integrability follows from the
integrable rescaled field by the coefficient-square bound. -/
theorem normalizedMass_ae_eq_sourceMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m s x η : ℝ} (hm : 0 < m) (hη : 0 ≤ η)
    {w : ℝ → ℝ} (hw : Integrable w) (hwm : Measurable w) (hw₀ : ∀ y, 0 ≤ w y)
    (V : Ω → ℝ × ℝ → ℝ)
    (hV : Measurable (fun p : Ω × (ℝ × ℝ) => rescaledField m s x (V p.1) p.2.1 p.2.2))
    (hV₀ : ∀ ω r y, 0 ≤ rescaledField m s x (V ω) r y)
    (hVi : Integrable (fun p : Ω × (ℝ × ℝ) => rescaledField m s x (V p.1) p.2.1 p.2.2)
      (μ.prod (sourceMeasure w))) :
    (fun ω => normalizedMass m s (proposalRate m x η (V ω) w)) =ᵐ[μ]
      fun ω => ∫ z, SBM.regularizedCoeff (η / Real.sqrt m)
        (rescaledField m s x (V ω) z.1 z.2) ∂sourceMeasure w := by
  letI := sourceMeasure_finite hw hw₀
  let f := fun p : Ω × (ℝ × ℝ) =>
    SBM.regularizedCoeff (η / Real.sqrt m) (rescaledField m s x (V p.1) p.2.1 p.2.2)
  have hf : Measurable f := by unfold f SBM.regularizedCoeff; fun_prop
  have hf2 : Integrable (fun p => f p ^ 2) (μ.prod (sourceMeasure w)) :=
    hVi.mono' (hf.pow_const _).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact SBM.regularizedCoeff_sq_le (by positivity) (hV₀ _ _ _))
  have hfi := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2).integrable one_le_two
  filter_upwards [hfi.prod_right_ae] with ω hω
  exact (normalizedMass_rescaled hm s x η (V ω) w).trans
    (sourceMeasure_integral_eq hwm hw₀ hω).symm

/-- Transfer the unit-box estimates all the way to the original physical
source. The time-space scaling introduces no additional moment factor
because the source already has its archived normalization. -/
theorem normalizedMass_macrobox_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m s x η : ℝ} (hm : 0 < m) (hη : 0 ≤ η)
    {w : ℝ → ℝ} (hw : Integrable w) (hwm : Measurable w) (hw₀ : ∀ y, 0 ≤ w y)
    (hsupp : ∀ y ∉ Icc (-2 : ℝ) 2, w y = 0)
    (V : Ω → ℝ × ℝ → ℝ) {X : Ω × (ℝ × ℝ) → ℝ} (hX : Measurable X)
    (hscale : ∀ ω r y, X (ω, r, y) = rescaledField m s x (V ω) r y)
    (hX₀ : ∀ p, 0 ≤ X p) {A c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hsmall : η / Real.sqrt m ≤ c / 8)
    (hXi : ∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, Integrable (fun ω => X (ω, z)) μ)
    (hupper : ∀ z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2,
      (∫ ω, X (ω, z) ∂μ) ≤ A * z.1 ^ (-(1 / 2 : ℝ)))
    (hmean : ∀ z ∈ occupationWindow, c ≤ ∫ ω, X (ω, z) ∂μ)
    (h2 : ∀ z ∈ occupationWindow, MemLp (fun ω => X (ω, z)) 2 μ)
    (hsq : ∀ z ∈ occupationWindow, (∫ ω, X (ω, z) ^ 2 ∂μ) ≤ K) :
    let J := fun ω => normalizedMass m s (proposalRate m x η (V ω) w)
    MemLp J 2 μ ∧
      (Real.sqrt (c / 2) / 2 * ((c / 2) ^ 2 / K)) *
        ((1 / 2) * ∫ y in Icc (-1 : ℝ) 1, w y) ≤ (∫ ω, J ω ∂μ) ∧
      (∫ ω, J ω ^ 2 ∂μ) ≤ 2 * A * (∫ y, w y) ^ 2 := by
  have h := sourceMeasure_moments hw hw₀ hsupp hX hX₀ hc hK
    (div_nonneg hη (Real.sqrt_nonneg _)) hsmall hXi hupper hmean h2 hsq
  have hx : X = (fun p => rescaledField m s x (V p.1) p.2.1 p.2.2) :=
    funext fun p => hscale p.1 p.2.1 p.2.2
  have ht := normalizedMass_ae_eq_sourceMeasure hm hη hw hwm hw₀ V (hx ▸ hX)
    (fun ω r y => hscale ω r y ▸ hX₀ (ω, r, y)) (hx ▸ h.1)
  have he : (fun ω => normalizedMass m s (proposalRate m x η (V ω) w)) =ᵐ[μ]
      fun ω => ∫ z, SBM.regularizedCoeff (η / Real.sqrt m) (X (ω, z)) ∂sourceMeasure w := by
    rw [hx]
    exact ht
  exact ⟨(memLp_congr_ae he).2 h.2.1, h.2.2.1.trans_eq (integral_congr_ae he.symm),
    (le_of_eq (integral_congr_ae (he.fun_comp (fun z : ℝ => z ^ 2)))).trans h.2.2.2⟩

end SBM.SelectionSourceMacrobox
