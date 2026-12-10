import SBM.RegularizedReplayMassWalsh

open MeasureTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

private theorem integral_sq_le_measure_mul_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ} (hg : Integrable (fun x => g x ^ 2) μ)
    (hgm : AEStronglyMeasurable g μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, g x ^ 2 ∂μ := by
  have hgp : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgm).2 hg
  have hp : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all _ fun x => abs_nonneg (g x)) (ae_of_all _ fun _ => zero_le_one)
    (show MemLp (fun x => |g x|) (ENNReal.ofReal 2) μ by simpa using hgp.abs)
    (show MemLp (fun _ => (1 : ℝ)) (ENNReal.ofReal 2) μ by simpa using hp)
  have h' : (∫ x, |g x| ∂μ) ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) * Real.sqrt (μ.real univ) := by
    simpa only [mul_one, abs_one, one_pow, integral_const, smul_eq_mul, Real.rpow_two, sq_abs,
      ← Real.sqrt_eq_rpow] using h
  have hB := (abs_integral_le_integral_abs (f := g)).trans h'
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hB 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (by positivity : 0 ≤ μ.real univ), mul_comm] at hsq

/-- A bounded compactly supported replay control gives square-integrable
total mass at each positive time. The mass need not be deterministically
bounded before restricting to a selected event. -/
theorem RegularizedReplayState.mass_memLp_two
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {t A T₀ : ℝ} (ht : 0 < t)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 T₀ ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hPos : ∀ ω r x, r ∈ Ioc 0 t → 0 ≤ U.field ω r x) :
    MemLp (fun ω => ∫ x, U.field ω t x) 2 P := by
  obtain ⟨G, hG⟩ := U.exists_mass_integrand hη hf hfI hBf hSupp hPos
  have hEq := U.mass_eq_walsh_add_source hη hf hfI hBf ht hSupp (fun ω x => hPos ω t x ⟨ht, le_rfl⟩) G hG
  let C := Ioc (0 : ℝ) t ×ˢ Icc (-A) A
  let μ := intensity.restrict C
  let S (ω : Ω) (p : SpaceTime) := U.source ω p.1 p.2
  have hC : MeasurableSet C := measurableSet_Ioc.prod measurableSet_Icc
  have hCμ : μ = (volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Icc (-A) A)) := by
    change ((volume : Measure SpaceTime).restrict (Ioi (0 : ℝ) ×ˢ univ)).restrict C = _
    rw [Measure.restrict_restrict_of_subset (show C ⊆ Ioi (0 : ℝ) ×ˢ univ from
      fun p hp => ⟨hp.1.1, mem_univ _⟩), Measure.volume_eq_prod ℝ ℝ, Measure.prod_restrict]
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) := ⟨by simp [Real.volume_Ioc]⟩
  haveI : IsFiniteMeasure (volume.restrict (Icc (-A) A)) := ⟨by simp [Real.volume_Icc]⟩
  haveI : IsFiniteMeasure μ := hCμ.symm ▸ inferInstance
  have hProd : (P.prod intensity).restrict (univ ×ˢ C) = P.prod μ := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hSm : Measurable (Function.uncurry S) :=
    (predictable_regularizedDriftSource η U.control U.field U.control_predictable U.field_predictable).mono
      F.predictable_le le_rfl
  have hField := U.integrable_mass_slab hη hf hfI hBf hSupp hPos
  have hSq : Integrable (fun z : Ω × SpaceTime => S z.1 z.2 ^ 2) (P.prod μ) := by
    have hField' : Integrable (fun z : Ω × SpaceTime => U.field z.1 z.2.1 z.2.2) (P.prod μ) := by
      rw [← hProd]
      apply (hField.mono_measure (Measure.restrict_le_self)).congr
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hC)] with z hz
      exact indicator_of_mem (show z ∈ timeCut Ω t from ⟨mem_univ _, hz.2.1, mem_univ _⟩) _
    apply (hField'.const_mul (U.bound ^ 2)).mono' (hSm.pow_const 2).aestronglyMeasurable
    rw [← hProd]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hC)] with w hw
    have hVal := regularizedCoeff_sq_le_abs hη (U.field w.1 w.2.1 w.2.2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (U.control w.1 w.2.1 w.2.2 * regularizedCoeff η (U.field w.1 w.2.1 w.2.2)) ^ 2 ≤ _
    rw [mul_pow]
    rw [abs_of_nonneg (hPos w.1 w.2.1 w.2.2 hw.2.1)] at hVal
    exact mul_le_mul (sq_le_sq.mpr ((U.control_bound _ _ _).trans_eq
      (abs_of_nonneg U.bound_nonneg).symm)) hVal (sq_nonneg _) (sq_nonneg _)
  let m (ω : Ω) := ∫ p, S ω p ∂μ
  have hMm : Measurable m := (hSm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hJ : Integrable (fun ω => m ω ^ 2) P :=
    (hSq.integral_prod_left.const_mul (μ.real univ)).mono' (hMm.pow_const 2).aestronglyMeasurable (by
      filter_upwards [hSq.prod_right_ae] with ω hi
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact integral_sq_le_measure_mul_sq hi
        ((hSm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable))
  have hMp : MemLp m 2 P := (memLp_two_iff_integrable_sq hMm.aestronglyMeasurable).mpr hJ
  have hTotal (ω : Ω) : (∫ p in Ioc (0 : ℝ) t ×ˢ (univ : Set ℝ), S ω p ∂intensity) = m ω := by
    rw [← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), show m ω = ∫ p in C, S ω p ∂intensity from rfl,
      ← integral_indicator hC]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      by_cases hp : p.1 ∈ Ioc (0 : ℝ) t
      · rw [indicator_of_mem (show p ∈ Ioc (0 : ℝ) t ×ˢ (univ : Set ℝ) from ⟨hp, mem_univ _⟩)]
        by_cases hx : p.2 ∈ Icc (-A) A
        · rw [indicator_of_mem (show p ∈ C from ⟨hp, hx⟩)]
        · rw [indicator_of_notMem (show p ∉ C from fun h => hx h.2)]
          have hc := hSupp ω p.1 p.2 hp.1 (fun h => hx h.2)
          simp [S, RegularizedReplayState.source, regularizedDriftSource, hc]
      · rw [indicator_of_notMem (show p ∉ Ioc (0 : ℝ) t ×ˢ (univ : Set ℝ) from fun h => hp h.1),
          indicator_of_notMem (show p ∉ C from fun h => hp h.1)]
  have h := ((memLp_const (∫ x, f x)).add (Lp.memLp (W.walshIntegral.integral G))).add hMp
  refine (memLp_congr_ae ?_).mp h
  filter_upwards [hEq] with ω he
  change (∫ x, f x) + W.walshIntegral.integral G ω + m ω = _
  exact (he.trans (by rw [hTotal])).symm

end SBM
