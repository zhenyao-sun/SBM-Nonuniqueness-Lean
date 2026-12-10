import SBM.SelectionLatticeScalarIto
import SBM.SelectionLatticeScalarVersions
import SBM.SelectionLatticeComparisonReduction

namespace SBM.SelectionLatticeCoordinate

open MeasureTheory Set Filter
open scoped Topology
open SBM.SelectionLatticeScalarGrid SBM.SelectionLatticeNegativePart SBM.SelectionLatticeDuhamel

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

private theorem integrable_time_probability_of_bounded_slices {T C : ℝ} (b : ℝ → Ω → ℝ)
    (hb : Measurable (Function.uncurry b))
    (hI : ∀ t ∈ Icc 0 T, Integrable (b t) P ∧ (∫ ω, |b t ω| ∂P) ≤ C) :
    Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))) := by
  let μ := volume.restrict (Ioc 0 T)
  have hm : Measurable (fun t => ∫ ω, ‖b t ω‖ ∂P) :=
    (hb.norm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hswap : Integrable (Function.uncurry b) (μ.prod P) := by
    refine (integrable_prod_iff (μ := μ) (ν := P) hb.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hI t (Ioc_subset_Icc_self ht)).1
    · refine (integrable_const C).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simpa only [Real.norm_eq_abs] using (hI t (Ioc_subset_Icc_self ht)).2
  simpa only [Function.comp_apply, Function.uncurry] using hswap.swap

set_option maxHeartbeats 1000000 in
/-- The scalar Itô identity for the real, same-noise site coordinate gap.
Its local Walsh integrand and the three neighboring coordinates are the
only process data used. -/
theorem expected_regularized_site_gap (W : WhiteNoise F) {h η T S ε v : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hT : 0 ≤ T) (hTS : T ≤ S) (hε : 0 < ε)
    (i : ℤ) (Y U : ℤ → ℝ → Ω → ℝ) (q Z : ℝ → Ω → ℝ) (k : PredictableL2 F)
    (hY : ∀ j, Adapted F.filtration (Y j)) (hU : ∀ j, Adapted F.filtration (U j))
    (hYc : ∀ j ω, Continuous (fun t => Y j t ω)) (hUc : ∀ j ω, Continuous (fun t => U j t ω))
    (v₀ : ℤ → ℝ) (hv₀ : v₀ i = v)
    (h₀ : ∀ j ω, coordinateGap Y U j 0 ω = v₀ j)
    (hq : Measurable (Function.uncurry q)) {Q K : ℝ} (hQ : 0 ≤ Q)
    (hqB : ∀ t ω, |q t ω| ≤ Q)
    (hMoment : ∀ j t, t ∈ Icc 0 T → Integrable (fun ω => (coordinateGap Y U j t ω) ^ 2) P ∧
      (∫ ω, (coordinateGap Y U j t ω) ^ 2 ∂P) ≤ K)
    (hZc : ∀ ω, Continuous (fun t => Z t ω))
    (hZ : ∀ t ∈ Icc 0 T, Z t =ᵐ[P] W.walshProcess k t)
    (hk : k.val =ᵐ[noiseProductMeasure P] fun z =>
      localRow h S i z.2 * (regularizedCoeff η (Y i z.2.1 z.1) -
        regularizedCoeff η (U i z.2.1 z.1)))
    (hPath : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      coordinateGap Y U i t ω = v +
        (∫ r in Ioc 0 t, neighborDrift h (fun j => coordinateGap Y U j r ω) i + q r ω)
          + Z t ω) :
    (∫ ω, smoothNeg ε (coordinateGap Y U i T ω) ∂P) = smoothNeg ε v +
      ∫ s in Ioc 0 T, ∫ ω, smoothSlope ε (coordinateGap Y U i s ω) *
        (neighborDrift h (fun j => coordinateGap Y U j s ω) i + q s ω) +
        smoothCurvature ε (coordinateGap Y U i s ω) * (coordinateNoiseGap h η Y U i s ω) ^ 2 / 2 ∂P := by
  let d := coordinateGap Y U
  let p := (2 * h ^ 2)⁻¹
  let L := (Real.sqrt h)⁻¹ * (2 * Real.sqrt η)⁻¹
  let X := d i
  let b (r : ℝ) (ω : Ω) := neighborDrift h (fun j => d j r ω) i + q r ω
  let c (r : ℝ) (ω : Ω) := regularizedCoeff η (Y i r ω) - regularizedCoeff η (U i r ω)
  let a (r : ℝ) (ω : Ω) := (coordinateNoiseGap h η Y U i r ω) ^ 2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hd (j : ℤ) : Adapted F.filtration (d j) := fun r => (hY j r).sub (hU j r)
  have hdc (j : ℤ) (ω : Ω) : Continuous (fun r => d j r ω) := (hYc j ω).sub (hUc j ω)
  have hj (j : ℤ) : Measurable (Function.uncurry (d j)) :=
    measurable_uncurry_of_continuous_of_measurable (hdc j)
      (fun r => (hd j r).measurable.mono (F.filtration.le _) le_rfl)
  have hreg : Continuous (regularizedCoeff η) := by unfold regularizedCoeff; fun_prop
  have haC (ω : Ω) : Continuous (fun r => a r ω) := by
    dsimp only [a, coordinateNoiseGap, normalizeCellCoeff]
    exact (continuous_const.mul ((hreg.comp (hYc i ω)).sub (hreg.comp (hUc i ω)))).pow 2
  have haD : Adapted F.filtration a := by
    intro r
    have H := ((hreg.measurable.comp (hY i r).measurable).sub
      (hreg.measurable.comp (hU i r).measurable)).const_mul ((Real.sqrt h)⁻¹)
    exact (H.pow_const 2).stronglyMeasurable
  have haM : Measurable (Function.uncurry a) :=
    measurable_uncurry_of_continuous_of_measurable haC
      (fun r => (haD r).measurable.mono (F.filtration.le _) le_rfl)
  have hbM : Measurable (Function.uncurry b) := by
    have H := ((((hj (i + 1)).add (hj (i - 1))).sub ((hj i).const_mul 2)).const_mul p).add hq
    simpa only [b, neighborDrift, smul_eq_mul, p, Function.uncurry] using H
  have haI : Integrable (fun z : Ω × ℝ => a z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))) := by
    apply integrable_time_probability_of_bounded_slices (C := L ^ 2 * K) a haM
    intro t ht
    have H := (hMoment i t ht).1.const_mul (L ^ 2)
    have hm := haM.comp (measurable_const.prodMk measurable_id : Measurable fun ω : Ω => (t, ω))
    have hdom (ω : Ω) : |a t ω| ≤ L ^ 2 * (d i t ω) ^ 2 := by
      have hb : |normalizeCellCoeff h (c t ω)| ≤ L * |d i t ω| :=
        abs_normalize_regularized_gap_le (h := h) hη (Y i t ω) (U i t ω)
      rw [abs_of_nonneg (show 0 ≤ a t ω from sq_nonneg _)]
      simpa only [a, coordinateNoiseGap, c, mul_pow, sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hi : Integrable (a t) P := H.mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hdom ω)
    refine ⟨hi, (integral_mono hi.abs H hdom).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hMoment i t ht).2 (sq_nonneg _)
  let E (r : ℝ) (ω : Ω) :=
    p * (|d (i + 1) r ω| + |d (i - 1) r ω| + 2 * |d i r ω|) + Q + a r ω
  have hEc (ω : Ω) : Continuous (fun r => E r ω) :=
    ((continuous_const.mul (((hdc _ ω).abs.add (hdc _ ω).abs).add
      (continuous_const.mul (hdc _ ω).abs))).add continuous_const).add (haC ω)
  have hEd : Adapted F.filtration E := fun r =>
    (((((hd _ r).norm.add (hd _ r).norm).add ((hd _ r).norm.const_mul 2)).const_mul p).add
      stronglyMeasurable_const).add (haD r)
  have abs_b (r : ℝ) (ω : Ω) : |b r ω| ≤
      p * (|d (i + 1) r ω| + |d (i - 1) r ω| + 2 * |d i r ω|) + Q := by
    change |p * (d (i + 1) r ω + d (i - 1) r ω - 2 * d i r ω) + q r ω| ≤ _
    refine (abs_add_le _ _).trans (add_le_add ?_ (hqB r ω))
    rw [abs_mul, abs_of_nonneg hp]
    apply mul_le_mul_of_nonneg_left _ hp
    refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hbI : Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))) := by
    have hdI (j : ℤ) : Integrable (fun z : Ω × ℝ => |d j z.2 z.1|)
        (P.prod (volume.restrict (Ioc 0 T))) := by
      apply integrable_time_probability_of_bounded_slices (C := K + 1) (fun r ω => |d j r ω|)
      · exact (hj j).abs
      intro r hr
      have hS : ∀ ω, |d j r ω| ≤ (d j r ω) ^ 2 + 1 := fun ω => by
        nlinarith only [sq_nonneg (|d j r ω| - 1), sq_abs (d j r ω), abs_nonneg (d j r ω)]
      have H := (hMoment j r hr).1.add (integrable_const (1 : ℝ))
      have hme : Measurable (fun ω => |d j r ω|) := ((hd j r).measurable.mono (F.filtration.le _) le_rfl).abs
      have hInt := H.mono' hme.aestronglyMeasurable
        (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs, abs_abs] using hS ω)
      refine ⟨hInt, ?_⟩
      simp only [abs_abs]
      refine (integral_mono hInt H hS).trans ?_
      change (∫ ω, (coordinateGap Y U j r ω) ^ 2 + 1 ∂P) ≤ K + 1
      rw [integral_add (hMoment j r hr).1 (integrable_const (1 : ℝ))]
      simpa only [integral_const, measureReal_univ_eq_one, one_smul] using
        add_le_add_right (hMoment j r hr).2 (1 : ℝ)
    have Hb := ((((hdI (i + 1)).add (hdI (i - 1))).add ((hdI i).const_mul 2)).const_mul p).add
      (integrable_const Q)
    exact Hb.mono' (hbM.comp measurable_swap).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using abs_b z.2 z.1)
  obtain ⟨M, A, hM, hA, hMc, hAc, h0, hMe, hAe⟩ := exists_continuous_walsh_and_square W k
  have hmZ := ae_all_Icc_eq_of_continuous M Z
    (Eventually.of_forall fun ω => (hMc ω).continuousOn)
    (Eventually.of_forall fun ω => (hZc ω).continuousOn)
    (fun t ht => (hMe t).trans (hZ t ht).symm)
  have hAeq := ae_all_Icc_eq_of_continuous A (fun t ω => ∫ r in Ioc 0 t, a r ω)
    (Eventually.of_forall fun ω => (hAc ω).continuousOn)
    (ae_continuousOn_timePrimitive hT a haI)
    (fun t ht => (hAe t).trans (crossEnergy_localRow_sq hh (ht.2.trans hTS) i k c hk))
  have HB : ∃ R : ℝ, 0 ≤ R ∧ ∀ ω, |v| ≤ R ∧ E 0 ω ≤ R := by
    let R := |v| + (p * (|v₀ (i + 1)| + |v₀ (i - 1)| + 2 * |v|) + Q + L ^ 2 * v ^ 2)
    have hR₀ : 0 ≤ p * (|v₀ (i + 1)| + |v₀ (i - 1)| + 2 * |v|) + Q + L ^ 2 * v ^ 2 := by positivity
    refine ⟨R, add_nonneg (abs_nonneg _) hR₀, fun ω => ⟨le_add_of_nonneg_right hR₀, ?_⟩⟩
    have ha₀ : a 0 ω ≤ L ^ 2 * v ^ 2 := by
      have H := abs_normalize_regularized_gap_le (h := h) hη (Y i 0 ω) (U i 0 ω)
      change |normalizeCellCoeff h (c 0 ω)| ≤ L * |d i 0 ω| at H
      have hzero : d i 0 ω = v := (h₀ i ω).trans hv₀
      rw [hzero] at H
      have H' := pow_le_pow_left₀ (abs_nonneg _) H 2
      simpa only [mul_pow, sq_abs] using H'
    simp only [E, R, d, h₀, hv₀]
    linarith only [ha₀, abs_nonneg v]
  obtain ⟨R, hR, hR'⟩ := HB
  have HH := expected_smoothNeg_ito hT hε hR X M A E b a (hd i) hEd hM hA
    (hdc i) hMc hAc hEc (fun ω => ⟨(h₀ i ω).trans hv₀, (h0 ω).1, hR' ω⟩) hbM haM hbI haI
    (Eventually.of_forall fun ω => Eventually.of_forall fun r => by
      have ha₀ : 0 ≤ a r ω := sq_nonneg _
      exact ⟨(abs_b r ω).trans (le_add_of_nonneg_right ha₀), ha₀,
        le_add_of_nonneg_left (add_nonneg (mul_nonneg hp (by positivity)) hQ)⟩) (by
      filter_upwards [hPath, hmZ, hAeq] with ω HP HZ HA
      intro t ht
      refine ⟨?_, HA t ht⟩
      dsimp only [X, d, b]
      rw [HP t ht, HZ t ht]
      ring)
  exact HH

end SBM.SelectionLatticeCoordinate
