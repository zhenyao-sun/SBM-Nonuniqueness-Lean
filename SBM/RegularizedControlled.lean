import SBM.RegularizedDrift

open MeasureTheory Set

namespace SBM

namespace BoundedPredictableField

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

noncomputable def ofSquareBound (u : Field Ω)
    (hm : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ} (hi : ∀ p : SpaceTime, Integrable (fun ω => u ω p.1 p.2 ^ 2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) : BoundedPredictableField F := by
  have hLp (p : SpaceTime) : MemLp (fun ω => u ω p.1 p.2) 2 P :=
    (memLp_two_iff_integrable_sq (((hm.mono F.predictable_le le_rfl).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).mpr (hi p)
  refine ⟨u, hm, hLp, ⟨Real.sqrt M, fun p => ?_⟩⟩
  apply Real.le_sqrt_of_sq_le
  rw [← dist_zero_right, dist_sq_L2_eq_integral]
  refine (integral_congr_ae ?_).le.trans (hb p)
  filter_upwards [(hLp p).coeFn_toLp, Lp.coeFn_zero ℝ 2 P] with ω hu hzero
  simp only [hu, hzero, Pi.zero_apply, sub_zero]

private noncomputable def add (u v : BoundedPredictableField F) : BoundedPredictableField F where
  val := fun ω t x => u.val ω t x + v.val ω t x
  predictable := u.predictable.add v.predictable
  squareIntegrable := fun p => (u.squareIntegrable p).add (v.squareIntegrable p)
  bounded := by
    obtain ⟨R, hR⟩ := u.bounded
    obtain ⟨S, hS⟩ := v.bounded
    refine ⟨R + S, fun p => ?_⟩
    change ‖MemLp.toLp ((fun ω => u.val ω p.1 p.2) + fun ω => v.val ω p.1 p.2) _‖ ≤ _
    rw [MemLp.toLp_add (u.squareIntegrable p) (v.squareIntegrable p)]
    exact (norm_add_le _ _).trans (add_le_add (hR p) (hS p))

private theorem atLp_add (u v : BoundedPredictableField F) (p : SpaceTime) :
    (u.add v).atLp p = u.atLp p + v.atLp p :=
  MemLp.toLp_add (u.squareIntegrable p) (v.squareIntegrable p)

private theorem exists_drift_field [IsProbabilityMeasure P]
    (D : Field Ω)
    (hm : Measurable[F.predictable] (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2))
    {M : ℝ} (hi : ∀ p : SpaceTime, Integrable (fun ω => D ω p.1 p.2 ^ 2) P)
    (hb : ∀ p : SpaceTime, (∫ ω, D ω p.1 p.2 ^ 2 ∂P) ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ V : BoundedPredictableField F,
      V.val = fun ω t x => if t ∈ Ioc a b then driftConvolution D ω t x else 0 := by
  classical
  let V : Field Ω := fun ω t x => if t ∈ Ioc a b then driftConvolution D ω t x else 0
  have hmeas : Measurable[F.predictable] (fun z : Ω × SpaceTime => V z.1 z.2.1 z.2.2) := by
    have hcut : MeasurableSet[F.predictable] {z : Ω × SpaceTime | z.2.1 ∈ Ioc a b} := by
      have heq : {z : Ω × SpaceTime | z.2.1 ∈ Ioc a b} =
          {z | 0 < z.2.1 ∧ z.2 ∈ Ioc a b ×ˢ (univ : Set ℝ)} := by
        ext z
        simp only [mem_setOf_eq, mem_prod, mem_univ, and_true]
        exact ⟨fun h => ⟨ha.trans_lt h.1, h⟩, And.right⟩
      rw [heq]
      exact F.predictable_spaceTime (measurableSet_Ioc.prod MeasurableSet.univ)
    exact Measurable.ite hcut (F.predictable_driftConvolution D hm) measurable_const
  have hM : 0 ≤ M := (integral_nonneg fun _ => sq_nonneg _).trans (hb (0, 0))
  have hbound (p : SpaceTime) : Integrable (fun ω => V ω p.1 p.2 ^ 2) P ∧
      (∫ ω, V ω p.1 p.2 ^ 2 ∂P) ≤ b ^ 2 * M := by
    by_cases hp : p.1 ∈ Ioc a b
    · have ht : 0 < p.1 := ha.trans_lt hp.1
      have hh := F.driftConvolution_sq_bound D hm hi hb ht p.2
      refine ⟨by simpa only [V, if_pos hp] using hh.1, ?_⟩
      simp only [V, if_pos hp]
      exact hh.2.trans (mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by simpa only [abs_of_nonneg ht.le, abs_of_nonneg (ha.trans hab)] using hp.2)) hM)
    · simp only [V, if_neg hp, zero_pow (by decide : 2 ≠ 0), integral_zero]
      exact ⟨integrable_zero Ω ℝ P, mul_nonneg (sq_nonneg _) hM⟩
  exact ⟨ofSquareBound V hmeas (fun p => (hbound p).1) (fun p => (hbound p).2), rfl⟩

end BoundedPredictableField

/-- The regularized mild equation with a bounded predictable multiplier
has a common slab length for extending any previous field. The prescribed
free term may include a predetermined source convolution. -/
theorem WhiteNoise.exists_controlled_regularized_slab
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {η : ℝ} (hη : 0 < η)
    (d : BoundedPredictableField F) (b : Field Ω)
    (hbm : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {B : ℝ} (hB : 0 ≤ B) (hba : ∀ ω t x, |b ω t x| ≤ B) :
    ∃ T > 0, ∀ a ≥ 0, ∀ prev : BoundedPredictableField F, ∃ u : BoundedPredictableField F,
      (∀ p : SpaceTime, p.1 ∈ Ioc a (a + T) → ∃ g : PredictableL2 F,
        g.val = regularizedConvolutionIntegrand η u.val p.1 p.2 ∧
        ∀ᵐ ω ∂P, u.val ω p.1 p.2 = d.val ω p.1 p.2 + W.walshIntegral.integral g ω +
          driftConvolution (regularizedDriftSource η b u.val) ω p.1 p.2) ∧
      (∀ p : SpaceTime, p.1 ∉ Ioc a (a + T) → ∀ ω, u.val ω p.1 p.2 = prev.val ω p.1 p.2) := by
  classical
  let K : ℝ := (2 * Real.sqrt η)⁻¹
  obtain ⟨T, hT, hnoise, hdrift⟩ := exists_regularized_controlled_time hη hB
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨T, hT, fun a ha prev => ?_⟩
  let merge := fun u => BoundedPredictableField.cut ha (a + T) u prev
  choose S hS _ using fun u : BoundedPredictableField F =>
    exists_regularized_update W hη (T := a + T) d (merge u)
  have hV (u : BoundedPredictableField F) :
      ∃ V : BoundedPredictableField F, V.val = fun ω r y => if r ∈ Ioc a (a + T) then
        driftConvolution (regularizedDriftSource η b (merge u).val) ω r y else 0 := by
    obtain ⟨M, hM⟩ := regularizedDriftSource_bound hη b (merge u) hbm hB hba
    exact BoundedPredictableField.exists_drift_field _ (predictable_regularizedDriftSource η b
      (merge u).val hbm (merge u).predictable) (fun p => (hM p).1) (fun p => (hM p).2) ha
      (le_add_of_nonneg_right hT.le)
  choose V hV using hV
  let Φ := fun u => merge ((S u).add (V u))
  have hΦ (u v : BoundedPredictableField F) (R : ℝ)
      (hR : ∀ p, dist (u.atLp p) (v.atLp p) ≤ R) (p : SpaceTime) :
      dist ((Φ u).atLp p) ((Φ v).atLp p) ≤ R / 2 := by
    have hRn : 0 ≤ R := dist_nonneg.trans (hR p)
    by_cases hp : p.1 ∈ Ioc a (a + T)
    · have hpdt : p.1 - a ≤ T := by linarith [hp.2]
      have hsame (ω : Ω) (s y : ℝ) (hs : s ≤ a) :
          (merge u).val ω s y = (merge v).val ω s y := by
        have hn : s ∉ Ioc a (a + T) := fun h => (not_lt_of_ge hs) h.1
        simp only [merge, BoundedPredictableField.cut, if_neg hn]
      have hmerge (q : SpaceTime) : dist ((merge u).atLp q) ((merge v).atLp q) ≤ R := by
        simp only [merge, BoundedPredictableField.atLp_cut]
        split
        · exact hR q
        · simpa only [dist_self] using hRn
      have hSdist : dist ((S u).atLp p) ((S v).atLp p) ≤ R / 4 := by
        obtain ⟨g, hg, hgu⟩ := hS u p ⟨ha.trans_lt hp.1, hp.2⟩
        obtain ⟨h, hh, hhv⟩ := hS v p ⟨ha.trans_lt hp.1, hp.2⟩
        have hm : Measurable (fun z : Ω × SpaceTime =>
            (merge u).val z.1 z.2.1 z.2.2 - (merge v).val z.1 z.2.1 z.2.2) :=
          ((merge u).predictable.sub (merge v).predictable).mono F.predictable_le le_rfl
        have hdiff (q : SpaceTime) :
            (∫ ω, ((merge u).val ω q.1 q.2 - (merge v).val ω q.1 q.2) ^ 2 ∂P) ≤ R ^ 2 := by
          rw [← BoundedPredictableField.dist_atLp_sq]
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg dist_nonneg, abs_of_nonneg hRn] using hmerge q)
        apply le_of_sq_le_sq _ (by positivity : 0 ≤ R / 4)
        rw [BoundedPredictableField.dist_atLp_sq]
        calc
          _ = ∫ ω, (W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ^ 2 ∂P := by
            apply integral_congr_ae
            filter_upwards [hgu, hhv] with ω hu hv
            rw [hu, hv]
            ring
          _ ≤ (K ^ 2 * (Real.sqrt (p.1 - a) / Real.sqrt Real.pi)) * R ^ 2 :=
            W.integral_sq_sub_regularizedConvolution_after_le hη (merge u).val (merge v).val
              ha hp.1.le p.2 g h hg hh hsame hm
              (fun q => (((merge u).squareIntegrable q).sub ((merge v).squareIntegrable q)).integrable_sq) hdiff
          _ ≤ _ := (mul_le_mul_of_nonneg_right (hnoise (p.1 - a) hpdt) (sq_nonneg _)).trans_eq (by ring)
      have hVdist : dist ((V u).atLp p) ((V v).atLp p) ≤ R / 4 := by
        apply le_of_sq_le_sq _ (by positivity : 0 ≤ R / 4)
        rw [BoundedPredictableField.dist_atLp_sq, hV u, hV v]
        simp only [if_pos hp]
        calc
          _ ≤ (p.1 - a) ^ 2 * ((B * K) ^ 2 * R ^ 2) :=
            integral_sq_sub_regularizedDriftConvolution_after_le hη b (merge u) (merge v)
              hbm hB hba ha hp.1 p.2 hsame hmerge
          _ = ((p.1 - a) * (B * K) * R) ^ 2 := by ring
          _ ≤ _ := sq_le_sq.mpr (by
            rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.1.le)
                (mul_nonneg hB hK)) hRn), abs_of_nonneg (by positivity : 0 ≤ R / 4)]
            exact (mul_le_mul_of_nonneg_right (hdrift (p.1 - a) hpdt) hRn).trans_eq (by ring))
      simp only [Φ, merge, BoundedPredictableField.atLp_cut, if_pos hp, BoundedPredictableField.atLp_add]
      exact (dist_add_add_le _ _ _ _).trans ((add_le_add hSdist hVdist).trans_eq (by ring))
    · simpa only [Φ, merge, BoundedPredictableField.atLp_cut, if_neg hp, dist_self] using
        (show 0 ≤ R / 2 by positivity)
  obtain ⟨u, hfix⟩ := BoundedPredictableField.exists_fixedPoint Φ hΦ
  have hAE (p : SpaceTime) :
      (fun ω => u.val ω p.1 p.2) =ᵐ[P] fun ω => (Φ u).val ω p.1 p.2 := by
    have hp := (Φ u).atLp_ae p
    rw [hfix p] at hp
    exact (u.atLp_ae p).symm.trans hp
  refine ⟨merge u, ?_, ?_⟩
  · intro p hp
    obtain ⟨g, hg, hEq⟩ := hS u p ⟨ha.trans_lt hp.1, hp.2⟩
    refine ⟨g, hg, ?_⟩
    filter_upwards [hAE p, hEq] with ω hu hω
    simp only [merge, BoundedPredictableField.cut, if_pos hp] at *
    rw [hu]
    simp only [Φ, merge, BoundedPredictableField.cut, if_pos hp,
      BoundedPredictableField.add, hV u, hω]
  · intro p hp ω
    simp only [merge, BoundedPredictableField.cut, if_neg hp]

end SBM
