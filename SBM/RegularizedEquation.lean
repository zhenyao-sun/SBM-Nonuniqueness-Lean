import SBM.DelayedConvolution
import SBM.PredictableFixedPoint
import SBM.RegularizedPicardMap

open MeasureTheory Set
open scoped NNReal ENNReal

namespace SBM

namespace BoundedPredictableField

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

theorem dist_atLp_sq (u v : BoundedPredictableField F) (p : SpaceTime) :
    dist (u.atLp p) (v.atLp p) ^ 2 = ∫ ω, (u.val ω p.1 p.2 - v.val ω p.1 p.2) ^ 2 ∂P := by
  rw [dist_sq_L2_eq_integral]
  apply integral_congr_ae
  filter_upwards [u.atLp_ae p, v.atLp_ae p] with ω hu hv
  rw [hu, hv]

theorem norm_atLp_sq (u : BoundedPredictableField F) (p : SpaceTime) :
    ‖u.atLp p‖ ^ 2 = ∫ ω, u.val ω p.1 p.2 ^ 2 ∂P := by
  have h := dist_atLp_sq u zero p
  rw [zero_atLp, dist_zero_right] at h
  simpa only [zero, sub_zero] using h

theorem exists_integral_sq_bound (u : BoundedPredictableField F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : SpaceTime, (∫ ω, u.val ω p.1 p.2 ^ 2 ∂P) ≤ M := by
  obtain ⟨R, hR⟩ := u.bounded
  refine ⟨(max R 0) ^ 2, sq_nonneg _, fun p => ?_⟩
  rw [← norm_atLp_sq]
  exact sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg (le_max_right _ _)]; exact (hR p).trans (le_max_left _ _))

noncomputable def cut {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (u v : BoundedPredictableField F) :
    BoundedPredictableField F where
  val := fun ω t x => if t ∈ Ioc a b then u.val ω t x else v.val ω t x
  predictable := by
    refine Measurable.ite ?_ u.predictable v.predictable
    have heq : {z : Ω × SpaceTime | z.2.1 ∈ Ioc a b} =
        {z | 0 < z.2.1 ∧ z.2 ∈ (Ioc a b ×ˢ (univ : Set ℝ))} := by
      ext z
      simp only [mem_setOf_eq, mem_prod, mem_univ, and_true]
      exact ⟨fun hz => ⟨ha.trans_lt hz.1, hz⟩, And.right⟩
    rw [heq]
    exact F.predictable_spaceTime (measurableSet_Ioc.prod MeasurableSet.univ)
  squareIntegrable := fun p => by
    by_cases hp : p.1 ∈ Ioc a b
    · simpa only [if_pos hp] using u.squareIntegrable p
    · simpa only [if_neg hp] using v.squareIntegrable p
  bounded := by
    obtain ⟨C, hC⟩ := u.bounded
    obtain ⟨D, hD⟩ := v.bounded
    refine ⟨max C D, fun p => ?_⟩
    by_cases hp : p.1 ∈ Ioc a b
    · simpa only [if_pos hp] using (hC p).trans (le_max_left C D)
    · simpa only [if_neg hp] using (hD p).trans (le_max_right C D)

theorem atLp_cut {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (u v : BoundedPredictableField F)
    (p : SpaceTime) :
    (cut ha b u v).atLp p = if p.1 ∈ Ioc a b then u.atLp p else v.atLp p := by
  by_cases hp : p.1 ∈ Ioc a b
  · simp only [cut, atLp, if_pos hp]
  · simp only [cut, atLp, if_neg hp]

end BoundedPredictableField

theorem exists_regularized_update {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : StochasticBasis Ω P} (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) {T : ℝ}
    (d u : BoundedPredictableField F) :
    ∃ v : BoundedPredictableField F,
      (∀ p : SpaceTime, p.1 ∈ Ioc 0 T → ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u.val p.1 p.2 ∧
        ∀ᵐ ω ∂P, v.val ω p.1 p.2 = d.val ω p.1 p.2 + W.walshIntegral.integral g ω) ∧
      (∀ p : SpaceTime, p.1 ∉ Ioc 0 T → ∀ ω, v.val ω p.1 p.2 = d.val ω p.1 p.2) := by
  classical
  obtain ⟨M, hM, hb⟩ := u.exists_integral_sq_bound
  obtain ⟨Y, hYm, _, hY⟩ := W.exists_predictable_regularizedConvolution hη
    u.val u.predictable hM (fun p => (u.squareIntegrable p).integrable_sq) hb
  let Z : Field Ω := fun ω t x => (timeCut Ω T).indicator
    (fun z : Ω × SpaceTime => Y z.1 z.2.1 z.2.2) (ω, t, x)
  have hZm : Measurable[F.predictable] (fun z : Ω × SpaceTime => Z z.1 z.2.1 z.2.2) :=
    hYm.indicator (F.predictable_timeCut T)
  let K : ℝ := (2 * Real.sqrt η)⁻¹ ^ 2 * M * (Real.sqrt T / Real.sqrt Real.pi)
  have hZi (p : SpaceTime) : MemLp (fun ω => Z ω p.1 p.2) 2 P := by
    apply (memLp_two_iff_integrable_sq ?_).mpr
    · by_cases hp : p.1 ∈ Ioc 0 T
      · let p' : ℝ≥0 × ℝ := (⟨p.1, hp.1.le⟩, p.2)
        simpa [Z, timeCut, hp, p'] using (hY p').2.1
      · simp [Z, timeCut, hp]
    · exact ((hZm.mono F.predictable_le le_rfl).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hZbound (p : SpaceTime) : ‖(hZi p).toLp (fun ω => Z ω p.1 p.2)‖ ≤ Real.sqrt K := by
    apply Real.le_sqrt_of_sq_le
    have heq : ‖(hZi p).toLp (fun ω => Z ω p.1 p.2)‖ ^ 2 = ∫ ω, Z ω p.1 p.2 ^ 2 ∂P := by
      rw [← dist_zero_right, dist_sq_L2_eq_integral]
      apply integral_congr_ae
      filter_upwards [(hZi p).coeFn_toLp, Lp.coeFn_zero ℝ 2 P] with ω hω hzero
      simp only [hω, hzero, Pi.zero_apply, sub_zero]
    rw [heq]
    by_cases hp : p.1 ∈ Ioc 0 T
    · let p' : ℝ≥0 × ℝ := (⟨p.1, hp.1.le⟩, p.2)
      have hYbound := (hY p').2.2
      simp only [p', NNReal.coe_mk] at hYbound
      have hz : (∫ ω, Z ω p.1 p.2 ^ 2 ∂P) ≤
          (2 * Real.sqrt η)⁻¹ ^ 2 * M * (Real.sqrt p.1 / Real.sqrt Real.pi) := by
        simpa [Z, timeCut, hp] using hYbound
      refine hz.trans ?_
      unfold K
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) hM)
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hp.2) (Real.sqrt_nonneg _)
    · have hK : 0 ≤ K := by positivity
      simpa [Z, timeCut, hp] using hK
  let v : BoundedPredictableField F :=
    { val := fun ω t x => d.val ω t x + Z ω t x
      predictable := d.predictable.add hZm
      squareIntegrable := fun p => (d.squareIntegrable p).add (hZi p)
      bounded := by
        obtain ⟨R, hR⟩ := d.bounded
        refine ⟨R + Real.sqrt K, fun p => ?_⟩
        change ‖MemLp.toLp ((fun ω => d.val ω p.1 p.2) + fun ω => Z ω p.1 p.2) _‖ ≤ _
        rw [MemLp.toLp_add (d.squareIntegrable p) (hZi p)]
        exact (norm_add_le _ _).trans (add_le_add (hR p) (hZbound p)) }
  refine ⟨v, ?_, ?_⟩
  · intro p hp
    let p' : ℝ≥0 × ℝ := (⟨p.1, hp.1.le⟩, p.2)
    obtain ⟨g, hg, hYD⟩ := (hY p').1
    refine ⟨g, hg, ?_⟩
    filter_upwards [hYD] with ω hω
    simp [v, Z, timeCut, hp, ← hω, p']
  · intro p hp ω
    simp [v, Z, timeCut, hp]

/-- At every positive coefficient regularization a common slab length
suffices to extend the mild equation. The supplied field is retained
exactly outside the slab, and an invariant pointwise moment budget
passes to the slab solution. -/
theorem WhiteNoise.exists_regularized_slab_with_pointwiseNorm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : StochasticBasis Ω P} (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) (d : BoundedPredictableField F) (q : ℝ≥0∞) (J : SpaceTime → ℝ≥0∞)
    (hUpdate : ∀ (v : BoundedPredictableField F),
      (∀ p : SpaceTime, eLpNorm (fun ω => v.val ω p.1 p.2) q P ≤ J p) →
      ∀ (p : SpaceTime), 0 < p.1 → ∀ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η v.val p.1 p.2 →
        eLpNorm (fun ω => d.val ω p.1 p.2 + W.walshIntegral.integral g ω) q P ≤ J p) :
    ∃ T > 0, ∀ a ≥ 0, ∀ prev : BoundedPredictableField F,
      (∀ p : SpaceTime, eLpNorm (fun ω => prev.val ω p.1 p.2) q P ≤ J p) →
      ∃ u : BoundedPredictableField F,
      (∀ p : SpaceTime, p.1 ∈ Ioc a (a + T) → ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u.val p.1 p.2 ∧
        ∀ᵐ ω ∂P, u.val ω p.1 p.2 = d.val ω p.1 p.2 + W.walshIntegral.integral g ω) ∧
      (∀ p : SpaceTime, p.1 ∉ Ioc a (a + T) → ∀ ω, u.val ω p.1 p.2 = prev.val ω p.1 p.2) ∧
      ∀ p : SpaceTime, eLpNorm (fun ω => u.val ω p.1 p.2) q P ≤ J p := by
  classical
  let C : ℝ := (2 * Real.sqrt η)⁻¹ ^ 2
  let B : ℝ := Real.sqrt Real.pi / (4 * (C + 1))
  let T : ℝ := B ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  have hB : 0 < B := by unfold B; positivity
  have hT : 0 < T := by unfold T; positivity
  have hfactor (t : ℝ) (ht : t ≤ T) :
      C * (Real.sqrt t / Real.sqrt Real.pi) ≤ 1 / 4 := by
    have hden : 0 < Real.sqrt Real.pi := by positivity
    have heq : Real.sqrt T = B := Real.sqrt_sq hB.le
    calc
      _ ≤ C * (Real.sqrt T / Real.sqrt Real.pi) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ht) hden.le) hC
      _ = C / (4 * (C + 1)) := by
        rw [heq]
        unfold B
        field_simp [hden.ne', show C + 1 ≠ 0 by positivity]
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 4 * (C + 1))).mpr (by ring_nf; linarith)
  refine ⟨T, hT, fun a ha prev hPrev => ?_⟩
  let merge := fun u => BoundedPredictableField.cut ha (a + T) u prev
  choose upd hupdin _ using fun u : BoundedPredictableField F =>
    exists_regularized_update W hη (T := a + T) d (merge u)
  let Φ := fun u => merge (upd u)
  have hΦin (u : BoundedPredictableField F) (p : SpaceTime) (hp : p.1 ∈ Ioc a (a + T)) :
      ∃ g : PredictableL2 F, g.val = regularizedConvolutionIntegrand η (merge u).val p.1 p.2 ∧
        ∀ᵐ ω ∂P, (Φ u).val ω p.1 p.2 = d.val ω p.1 p.2 + W.walshIntegral.integral g ω := by
    obtain ⟨g, hg, hEq⟩ := hupdin u p ⟨ha.trans_lt hp.1, hp.2⟩
    exact ⟨g, hg, by simpa only [Φ, merge, BoundedPredictableField.cut, if_pos hp] using hEq⟩
  have hΦ (u v : BoundedPredictableField F) (R : ℝ)
      (hR : ∀ p, dist (u.atLp p) (v.atLp p) ≤ R) (p : SpaceTime) :
      dist ((Φ u).atLp p) ((Φ v).atLp p) ≤ R / 2 := by
    have hRn : 0 ≤ R := dist_nonneg.trans (hR p)
    by_cases hp : p.1 ∈ Ioc a (a + T)
    · obtain ⟨g, hg, hgu⟩ := hΦin u p hp
      obtain ⟨h, hh, hhv⟩ := hΦin v p hp
      have hsame (ω : Ω) (s y : ℝ) (hs : s ≤ a) :
          (merge u).val ω s y = (merge v).val ω s y := by
        have hn : s ∉ Ioc a (a + T) := fun h => (not_lt_of_ge hs) h.1
        simp only [merge, BoundedPredictableField.cut, if_neg hn]
      have hm : Measurable (fun z : Ω × SpaceTime =>
          (merge u).val z.1 z.2.1 z.2.2 - (merge v).val z.1 z.2.1 z.2.2) :=
        ((merge u).predictable.sub (merge v).predictable).mono F.predictable_le le_rfl
      have hdistMerge (r : SpaceTime) : dist ((merge u).atLp r) ((merge v).atLp r) ≤ R := by
        simp only [merge, BoundedPredictableField.atLp_cut]
        split
        · exact hR r
        · simpa only [dist_self] using hRn
      have hdiff (r : SpaceTime) :
          (∫ ω, ((merge u).val ω r.1 r.2 - (merge v).val ω r.1 r.2) ^ 2 ∂P) ≤ R ^ 2 := by
        rw [← BoundedPredictableField.dist_atLp_sq]
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg dist_nonneg, abs_of_nonneg hRn] using hdistMerge r)
      have hdist : dist ((Φ u).atLp p) ((Φ v).atLp p) ^ 2 ≤ (R / 2) ^ 2 := by
        rw [BoundedPredictableField.dist_atLp_sq]
        calc
          _ = ∫ ω, (W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ^ 2 ∂P := by
            apply integral_congr_ae
            filter_upwards [hgu, hhv] with ω hu hv
            rw [hu, hv]
            ring
          _ ≤ (C * (Real.sqrt (p.1 - a) / Real.sqrt Real.pi)) * R ^ 2 :=
            W.integral_sq_sub_regularizedConvolution_after_le hη (merge u).val (merge v).val
              ha hp.1.le p.2 g h hg hh hsame hm
              (fun r => (((merge u).squareIntegrable r).sub ((merge v).squareIntegrable r)).integrable_sq) hdiff
          _ ≤ _ := (mul_le_mul_of_nonneg_right
            (hfactor (p.1 - a) (by linarith [hp.2])) (sq_nonneg R)).trans_eq (by ring)
      exact le_of_sq_le_sq hdist (by positivity)
    · simpa only [Φ, merge, BoundedPredictableField.atLp_cut, if_neg hp, dist_self] using
        (show 0 ≤ R / 2 by positivity)
  have hMerge (u : BoundedPredictableField F)
      (hu : ∀ p : SpaceTime, eLpNorm (fun ω => u.val ω p.1 p.2) q P ≤ J p) (p : SpaceTime) :
      eLpNorm (fun ω => (merge u).val ω p.1 p.2) q P ≤ J p := by
    by_cases hp : p.1 ∈ Ioc a (a + T)
    · simpa only [merge, BoundedPredictableField.cut, if_pos hp] using hu p
    · simpa only [merge, BoundedPredictableField.cut, if_neg hp] using hPrev p
  have hStep (u : BoundedPredictableField F)
      (hu : ∀ p : SpaceTime, eLpNorm (fun ω => u.val ω p.1 p.2) q P ≤ J p) (p : SpaceTime) :
      eLpNorm (fun ω => (Φ u).val ω p.1 p.2) q P ≤ J p := by
    by_cases hp : p.1 ∈ Ioc a (a + T)
    · obtain ⟨g, hg, he⟩ := hΦin u p hp
      rw [eLpNorm_congr_ae he]
      exact hUpdate (merge u) (hMerge u hu) p (ha.trans_lt hp.1) g hg
    · simpa only [Φ, merge, BoundedPredictableField.cut, if_neg hp] using hPrev p
  obtain ⟨u, hfix, hNorm⟩ := BoundedPredictableField.exists_fixedPoint_with_pointwiseNorm Φ hΦ q J hStep
  have hAE (p : SpaceTime) :
      (fun ω => u.val ω p.1 p.2) =ᵐ[P] fun ω => (Φ u).val ω p.1 p.2 := by
    have hp := (Φ u).atLp_ae p
    rw [hfix p] at hp
    exact (u.atLp_ae p).symm.trans hp
  refine ⟨merge u, ?_, ?_, hMerge u hNorm⟩
  · intro p hp
    obtain ⟨g, hg, hEq⟩ := hΦin u p hp
    exact ⟨g, hg, by
      simpa only [merge, BoundedPredictableField.cut, if_pos hp] using (hAE p).trans hEq⟩
  · intro p hp ω
    simp only [merge, BoundedPredictableField.cut, if_neg hp]

/-- A regularized slab extension without an additional moment budget. -/
theorem WhiteNoise.exists_regularized_slab {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : StochasticBasis Ω P} (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) (d : BoundedPredictableField F) :
    ∃ T > 0, ∀ a ≥ 0, ∀ prev : BoundedPredictableField F, ∃ u : BoundedPredictableField F,
      (∀ p : SpaceTime, p.1 ∈ Ioc a (a + T) → ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u.val p.1 p.2 ∧
        ∀ᵐ ω ∂P, u.val ω p.1 p.2 = d.val ω p.1 p.2 + W.walshIntegral.integral g ω) ∧
      (∀ p : SpaceTime, p.1 ∉ Ioc a (a + T) → ∀ ω, u.val ω p.1 p.2 = prev.val ω p.1 p.2) := by
  obtain ⟨T, hT, h⟩ := W.exists_regularized_slab_with_pointwiseNorm hη d 2 (fun _ => ∞)
    (fun _ _ _ _ _ _ => le_top)
  refine ⟨T, hT, fun a ha prev => ?_⟩
  obtain ⟨u, hu, hPrev, _⟩ := h a ha prev (fun _ => le_top)
  exact ⟨u, hu, hPrev⟩

/-- A local mild solution of the regularized equation with a prescribed
predictable free term. The solution is identified at each deterministic
point in L². -/
theorem WhiteNoise.exists_local_regularized_mild {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : StochasticBasis Ω P} (W : WhiteNoise F)
    {η : ℝ} (hη : 0 < η) (d : BoundedPredictableField F) :
    ∃ T > 0, ∃ u : BoundedPredictableField F,
      (∀ p : SpaceTime, p.1 ∈ Ioc 0 T → ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u.val p.1 p.2 ∧
        ∀ᵐ ω ∂P, u.val ω p.1 p.2 = d.val ω p.1 p.2 + W.walshIntegral.integral g ω) ∧
      (∀ p : SpaceTime, p.1 ∉ Ioc 0 T → ∀ ω, u.val ω p.1 p.2 = d.val ω p.1 p.2) := by
  obtain ⟨T, hT, h⟩ := W.exists_regularized_slab hη d
  exact ⟨T, hT, by simpa only [zero_add] using h 0 le_rfl d⟩

end SBM
