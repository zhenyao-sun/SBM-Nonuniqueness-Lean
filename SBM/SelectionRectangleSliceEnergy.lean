import SBM.SelectionObservationPath
import SBM.SelectionSignLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
open scoped Topology

namespace SBM.SelectionRectangleSliceEnergy

open SBM.SelectionObservationPath SBM.SelectionSignProjection SBM.SelectionSignLaw

private def clampRectangle (p : ℝ × ℝ) : observationRectangle :=
  ⟨(max 1 (min 3 p.1), max (-3) (min 3 p.2)),
    ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩⟩

private theorem continuous_clampRectangle : Continuous clampRectangle :=
  ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
    (continuous_const.max (continuous_const.min continuous_snd))).subtype_mk _

/-- The exact space slice of a continuous rectangle observation, with the
time argument clipped only when it lies outside the observation window. -/
noncomputable def rectangleSlice (u : C(observationRectangle, ℝ)) (t : ℝ) : ℝ :=
  ∫ x in Icc (-3:ℝ) 3, (u (clampRectangle (t,x)))^2

@[simp] theorem rectangleSlice_nonneg (u : C(observationRectangle, ℝ)) (t : ℝ) :
    0 ≤ rectangleSlice u t := integral_nonneg fun _ => sq_nonneg _

/-- On the observation window the slice uses the original time
and spatial coordinates. -/
theorem rectangleSlice_eq_of_spatial {u : C(observationRectangle, ℝ)} {t : ℝ}
    (ht : t ∈ Icc (1:ℝ) 3) {v : ℝ → ℝ}
    (hv : ∀ x (hx : x ∈ Icc (-3:ℝ) 3), v x = u ⟨(t,x),ht,hx⟩) :
    rectangleSlice u t = ∫ x in Icc (-3:ℝ) 3, (v x)^2 := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have he : clampRectangle (t,x) = ⟨(t,x),ht,hx⟩ := by
    apply Subtype.ext
    exact Prod.ext
      (by simp only [clampRectangle,min_eq_right ht.2,max_eq_right ht.1])
      (by simp only [clampRectangle,min_eq_right hx.2,max_eq_right hx.1])
  change (u (clampRectangle (t,x)))^2 = (v x)^2
  rw [he,hv x hx]

/-- The exact product-integral energy of a measurable spatial slice
equals its expected rectangle slice energy at the same time. -/
theorem expected_rectangleSlice_eq_of_spatial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P]
    {U : Ω → C(observationRectangle,ℝ)} {t : ℝ} (ht : t ∈ Icc (1:ℝ) 3)
    {v : Ω × ℝ → ℝ}
    (hv : ∀ᵐ ω ∂P, ∀ x (hx : x ∈ Icc (-3:ℝ) 3), v (ω,x) = U ω ⟨(t,x),ht,hx⟩)
    (hi : Integrable (fun p => v p^2) (P.prod (volume.restrict (Icc (-3:ℝ) 3)))) :
    (∫ p, v p^2 ∂P.prod (volume.restrict (Icc (-3:ℝ) 3))) = ∫ ω, rectangleSlice (U ω) t ∂P := by
  rw [integral_prod _ hi]
  exact integral_congr_ae (hv.mono fun _ hw => (rectangleSlice_eq_of_spatial ht hw).symm)

/-- Fubini identifies the Hilbert observation norm with the integral of
the expected time-slice energies. This is the representation required
by the finite separation protocol. -/
theorem rectangleSlice_energy_identity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U : Ω → C(observationRectangle, ℝ)} (hU : StronglyMeasurable U)
    (hLp : MemLp (fun ω => ContinuousMap.toLp 2 observationMeasure ℝ (U ω)) 2 P) :
    let energy (t : ℝ) := ∫ ω, rectangleSlice (U ω) t ∂P
    IntervalIntegrable energy volume 1 3 ∧ (∀ t, 0 ≤ energy t) ∧
    (∫ t in (1:ℝ)..3, energy t) =
      ∫ ω, ‖ContinuousMap.toLp 2 observationMeasure ℝ (U ω)‖^2 ∂P := by
  let μ := (volume : Measure ℝ).restrict (Icc (1:ℝ) 3)
  let ν := (volume : Measure ℝ).restrict (Icc (-3:ℝ) 3)
  let E (p : Ω × ℝ) := rectangleSlice (U p.1) p.2
  have hF (ω : Ω) : (∫ t, E (ω,t) ∂μ) =
      ‖ContinuousMap.toLp 2 observationMeasure ℝ (U ω)‖^2 := by
    let f (p : ℝ × ℝ) := (U ω (clampRectangle p))^2
    have hfm : Measurable f := (((U ω).continuous.comp continuous_clampRectangle).pow 2).measurable
    have hb (p : ℝ × ℝ) : ‖f p‖ ≤ ‖U ω‖^2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [Real.norm_eq_abs,sq_abs] using
        pow_le_pow_left₀ (norm_nonneg (U ω (clampRectangle p))) ((U ω).norm_coe_le_norm _) 2
    have hfi : Integrable f (μ.prod ν) := Integrable.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ hb)
    change (∫ t, ∫ x, f (t,x) ∂ν ∂μ) = _
    rw [← integral_prod f hfi]
    have hprod : μ.prod ν = (volume : Measure (ℝ × ℝ)).restrict observationRectangle := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_restrict _ _
    rw [hprod,← integral_subtype_comap measurable_observationRectangle f,
      ← real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      have hcp : clampRectangle p.val = p := by
        apply Subtype.ext
        exact Prod.ext
          (by simp only [clampRectangle,min_eq_right p.property.1.2,max_eq_right p.property.1.1])
          (by simp only [clampRectangle,min_eq_right p.property.2.2,max_eq_right p.property.2.1])
      simp only [f,hcp,RCLike.conj_to_real,pow_two]
  have hEm : StronglyMeasurable E := by
    letI : MeasurableSpace C(observationRectangle,ℝ) := borel _
    letI : BorelSpace C(observationRectangle,ℝ) := ⟨rfl⟩
    let f (p : (Ω × ℝ) × ℝ) := (U p.1.1 (clampRectangle (p.1.2,p.2)))^2
    have heval : Continuous (fun p : C(observationRectangle,ℝ) × observationRectangle => p.1 p.2) :=
      continuous_eval
    have harg : Measurable (fun p : (Ω × ℝ) × ℝ =>
        (U p.1.1, clampRectangle (p.1.2,p.2))) :=
      (hU.measurable.comp measurable_fst.fst).prodMk
        (continuous_clampRectangle.measurable.comp (measurable_fst.snd.prodMk measurable_snd))
    have hf : Measurable f := (heval.measurable.comp harg).pow_const 2
    exact hf.stronglyMeasurable.integral_prod_right' (ν := ν)
  have hEi (ω : Ω) : Integrable (fun t => E (ω,t)) μ := by
    have hmm := hEm.comp_measurable ((measurable_const (a := ω)).prodMk measurable_id)
    refine Integrable.of_bound hmm.aestronglyMeasurable (ν.real univ * ‖U ω‖^2) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (rectangleSlice_nonneg _ _)]
    have hFt : Integrable (fun x => (U ω (clampRectangle (t,x)))^2) ν := by
      have hcnt : Continuous (fun x => (U ω (clampRectangle (t,x)))^2) :=
        ((U ω).continuous.comp (continuous_clampRectangle.comp (continuous_const.prodMk continuous_id))).pow 2
      refine Integrable.of_bound hcnt.aestronglyMeasurable (‖U ω‖^2) (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀
        (norm_nonneg _) ((U ω).norm_coe_le_norm (clampRectangle (t,x))) 2
    change (∫ x, (U ω (clampRectangle (t,x)))^2 ∂ν) ≤ _
    refine (integral_mono hFt (integrable_const (‖U ω‖^2)) fun x => ?_).trans_eq ?_
    · simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀
        (norm_nonneg _) ((U ω).norm_coe_le_norm (clampRectangle (t,x))) 2
    · rw [integral_const,smul_eq_mul]
  have hE : Integrable E (P.prod μ) := by
    refine (integrable_prod_iff hEm.aestronglyMeasurable).mpr ⟨ae_of_all _ hEi,?_⟩
    have hEq (ω : Ω) : (∫ t, ‖E (ω,t)‖ ∂μ) =
        ‖ContinuousMap.toLp 2 observationMeasure ℝ (U ω)‖^2 :=
      (integral_congr_ae (ae_of_all _ fun t => Real.norm_of_nonneg (rectangleSlice_nonneg _ _))).trans (hF ω)
    simpa only [hEq] using (show Integrable (fun ω =>
      ‖ContinuousMap.toLp 2 observationMeasure ℝ (U ω)‖^2) P from hLp.integrable_norm_pow' (p := 2))
  have hi := hE.integral_prod_right
  have hi' : IntegrableOn (fun t => ∫ ω, rectangleSlice (U ω) t ∂P) (Icc (1:ℝ) 3) := hi
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1:ℝ) ≤ 3)).mpr
    (hi'.mono_set Ioc_subset_Icc_self),fun t => integral_nonneg (fun _ => rectangleSlice_nonneg _ _),?_⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 3),← integral_Icc_eq_integral_Ioc]
  change (∫ t, ∫ ω, E (ω,t) ∂P ∂μ) = _
  rw [← integral_prod_symm E hE,integral_prod E hE]
  exact integral_congr_ae (ae_of_all _ hF)

/-- Forming the conditional forced-sign difference commutes with any linear
observation map. -/
theorem branchDifference_map {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (L : E →ₗ[ℝ] E')
    {n : ℕ} (i : Fin n) (V : Signs n → E) (s : Signs n) :
    L (branchDifference n i.val V s) = branchDifference n i.val (L ∘ V) s := by
  simp only [← projection_forceSign_difference i,signProjection_eq_mean_fill,← signMean_linear,
    Function.comp_apply,map_sub]

/-- The finite sign energy is exactly the expected time-slice energy of
the continuous forced-sign difference. -/
theorem sign_rectangle_slice_energy {B : Type*} [MeasurableSpace B] {μ : Measure B}
    [IsFiniteMeasure μ] {n : ℕ} (i : Fin n) {V : B × Signs n → C(observationRectangle,ℝ)}
    (hV : ∀ s, StronglyMeasurable (fun b => V (b,s)))
    (h₂ : ∀ s, MemLp (fun b => ContinuousMap.toLp 2 observationMeasure ℝ (V (b,s))) 2 μ) :
    let Δ (p : B × Signs n) := branchDifference n i.val (fun s => V (p.1,s)) p.2
    let Q := μ.prod (fairSigns n)
    let energy (t : ℝ) := ∫ p, rectangleSlice (Δ p) t ∂Q
    IntervalIntegrable energy volume 1 3 ∧ (∀ t, 0 ≤ energy t) ∧
      (∫ t in (1:ℝ)..3, energy t) = ∫ p, ‖branchDifference n i.val
        (fun s => ContinuousMap.toLp 2 observationMeasure ℝ (V (p.1,s))) p.2‖^2 ∂Q := by
  let Δ (p : B × Signs n) := branchDifference n i.val (fun s => V (p.1,s)) p.2
  let Q := μ.prod (fairSigns n)
  let L := ContinuousMap.toLp (E := ℝ) 2 observationMeasure ℝ
  have hΔ : StronglyMeasurable Δ := by
    refine finite_right_stronglyMeasurable (f := Δ) fun s => ?_
    simp only [Δ,← projection_forceSign_difference i,signProjection_eq_mean_fill,signMean]
    exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun u _ =>
      (hV (forceSign (fillSuffix i.val s u) i true)).sub
        (hV (forceSign (fillSuffix i.val s u) i false))).const_smul (((2:ℝ)^n)⁻¹)
  have hEq (p : B × Signs n) : L (Δ p) =
      branchDifference n i.val (fun s => L (V (p.1,s))) p.2 := by
    exact branchDifference_map L.toLinearMap i _ _
  have hΔL : StronglyMeasurable (fun p => L (Δ p)) := L.continuous.comp_stronglyMeasurable hΔ
  have hLp : MemLp (fun p => L (Δ p)) 2 Q := by
    apply (memLp_two_iff_integrable_sq_norm hΔL.aestronglyMeasurable).mpr
    simp_rw [hEq]
    have hSec (s : Signs n) : MemLp (fun b => branchDifference n i.val (fun z => L (V (b,z))) s) 2 μ := by
      simp only [← projection_forceSign_difference i,signProjection_eq_mean_fill,signMean]
      exact (memLp_finset_sum Finset.univ (fun u _ =>
        (h₂ (forceSign (fillSuffix i.val s u) i true)).sub
          (h₂ (forceSign (fillSuffix i.val s u) i false)))).const_smul (((2:ℝ)^n)⁻¹)
    have hSm (s : Signs n) : StronglyMeasurable (fun b => branchDifference n i.val
        (fun z => L (V (b,z))) s) := by
      have he : (fun b => branchDifference n i.val (fun z => L (V (b,z))) s) =
          fun b => L (Δ (b,s)) := funext fun b => (hEq (b,s)).symm
      rw [he]
      exact hΔL.comp_measurable (measurable_id.prodMk (measurable_const (a := s)))
    exact finite_right_integrable (fun s => (hSm s).norm.pow 2)
      (fun s => (hSec s).integrable_norm_pow' (p := 2))
  obtain ⟨hi,hn,he⟩ := rectangleSlice_energy_identity (P := Q) hΔ hLp
  refine ⟨hi,hn,he.trans ?_⟩
  apply integral_congr_ae
  exact ae_of_all _ fun p => congrArg (fun f => ‖f‖^2) (hEq p)

end SBM.SelectionRectangleSliceEnergy
