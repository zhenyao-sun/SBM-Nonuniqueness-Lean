import SBM.SelectionLatticeMildKernel
import SBM.PredictableFixedPoint

namespace SBM.SelectionLatticeMild

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
open SBM.SelectionLatticeMildKernel SBM.SelectionLatticeWalshCells
open SBM.SelectionLatticeHeatSemigroup

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

/-- Spatial relabeling preserves predictability, including when many spatial points
are mapped to the same lattice site. -/
theorem predictable_spatialRelabel {q : ℝ → ℝ} (hq : Measurable q) :
    Measurable[F.predictable, F.predictable] (fun z : Ω × SpaceTime => (z.1, z.2.1, q z.2.2)) := by
  refine @measurable_generateFrom _ _ F.predictable _ _ ?_
  intro E hE
  rcases hE with ⟨r, A, hA, rfl⟩ | ⟨A, B, hA, hB, rfl⟩
  · let B := q ⁻¹' r.spatial
    let r' (n : ℕ) : Rectangle := { r with
      spatial := B ∩ (noiseWindow n).spatial
      measurable_spatial := (hq r.measurable_spatial).inter (noiseWindow n).measurable_spatial
      finite_spatial := (measure_mono inter_subset_right).trans_lt (noiseWindow n).finite_spatial }
    have heq : (fun z : Ω × SpaceTime => (z.1, z.2.1, q z.2.2)) ⁻¹' (A ×ˢ r.region) =
        ⋃ n, A ×ˢ (r' n).region := by
      ext z
      simp only [mem_preimage, mem_prod, Rectangle.region, mem_iUnion, r', mem_inter_iff, B]
      constructor
      · intro hz
        obtain ⟨n, hn⟩ := exists_nat_ge |z.2.2|
        exact ⟨n, hz.1, hz.2.1, hz.2.2, abs_le.mp hn⟩
      · rintro ⟨n, hA', ht, hy, _⟩
        exact ⟨hA', ht, hy⟩
    rw [heq]
    exact @MeasurableSet.iUnion _ _ F.predictable _ _ fun n =>
      MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨r' n, A, hA, rfl⟩)
  · exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, q ⁻¹' B, hA, hq hB, rfl⟩)

private theorem predictable_causalWeight {r : SpaceTime → ℝ} (hr : Measurable r)
    (hzero : ∀ z, z.1 ≤ 0 → r z = 0) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => r z.2) := by
  intro B hB
  let A : Set (Ω × SpaceTime) := {z | 0 < z.2.1 ∧ z.2 ∈ r ⁻¹' B}
  let S : Set (Ω × SpaceTime) := {z | 0 < z.2.1 ∧ z.2 ∈ (univ : Set SpaceTime)}
  classical
  have he : (fun z : Ω × SpaceTime => r z.2) ⁻¹' B =
      A ∪ (if (0 : ℝ) ∈ B then Sᶜ else ∅) := by
    ext z
    by_cases hz : 0 < z.2.1
    · by_cases hb : (0 : ℝ) ∈ B <;> simp [A, S, hz, hb]
    · by_cases hb : (0 : ℝ) ∈ B <;> simp [A, S, hz, hb, hzero z.2 (le_of_not_gt hz)]
  rw [he]
  refine @MeasurableSet.union _ F.predictable _ _ (F.predictable_spaceTime (hr hB)) ?_
  split_ifs
  · exact (F.predictable_spaceTime MeasurableSet.univ).compl
  · exact @MeasurableSet.empty _ F.predictable

private theorem dampedRow_predictable {h : ℝ} (hh : 0 < h) (a t : ℝ) (i : ℤ) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => dampedRow h a t i z.2) :=
  predictable_causalWeight (measurable_dampedRow_at hh a t i) (fun z hz =>
    if_neg fun hp : 0 < z.1 ∧ z.1 < t => hp.1.not_ge hz)

private theorem measurable_source_before (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2)) (t : ℝ) :
    @Measurable (Ω × SpaceTime) ℝ ((F.filtration t).prod inferInstance) _
      (fun z => if 0 < z.2.1 ∧ z.2.1 < t then b z.1 z.2.1 z.2.2 else 0) := by
  letI : MeasurableSpace Ω := F.filtration t
  let E : Set (Ω × SpaceTime) := {z | 0 < z.2.1 ∧ z.2.1 < t}
  have hE : MeasurableSet E := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const) |>.preimage measurable_snd
  have hm : Measurable[_, (@StochasticBasis.predictable Ω mΩ P F)] (Subtype.val : E → Ω × SpaceTime) := by
    apply measurable_generateFrom
    intro S hS
    rcases hS with ⟨r, A, hA, rfl⟩ | ⟨A, B, _, _, rfl⟩
    · by_cases hr : r.start ≤ t
      · exact measurable_subtype_coe (((@StochasticBasis.filtration Ω mΩ P F).mono hr _ hA).prod r.measurableSet_region)
      · have he : (Subtype.val : E → Ω × SpaceTime) ⁻¹' (A ×ˢ r.region) = ∅ := by
          ext z
          exact ⟨fun hz => (hr (hz.2.1.1.le.trans z.2.2.le)).elim, fun hz => hz.elim⟩
        rw [he]
        exact MeasurableSet.empty
    · have he : (Subtype.val : E → Ω × SpaceTime) ⁻¹' (A ×ˢ ({0} ×ˢ B)) = ∅ := by
        ext z
        exact ⟨fun hz => (z.2.1.ne' hz.2.1).elim, fun hz => hz.elim⟩
      rw [he]
      exact MeasurableSet.empty
  have hu := (MeasurableEmbedding.subtype_coe hE).measurable_extend (hb.comp hm) (measurable_const (a := (0 : ℝ)))
  convert hu using 1
  funext z
  have heq : (0 < z.2.1 ∧ z.2.1 < t) ↔ z ∈ Set.range (Subtype.val : E → Ω × SpaceTime) := by
    rw [Subtype.range_coe]
    rfl
  by_cases hz : 0 < z.2.1 ∧ z.2.1 < t
  · rw [if_pos hz]
    exact (Function.Injective.extend_apply (f := (Subtype.val : E → Ω × SpaceTime))
      Subtype.val_injective (fun e : E => b e.1.1 e.1.2.1 e.1.2.2) (fun _ => (0 : ℝ)) ⟨z, hz⟩).symm
  · rw [if_neg hz, Function.extend_apply' _ _ _ (fun H => hz (heq.mpr H))]

/-- Initial mass transported by the Poisson semigroup. -/
noncomputable def initialFlow (h : ℝ) (f : ℤ → ℝ) (t : ℝ) (i : ℤ) : ℝ :=
  ∫ y, spatialRow h t i y * f (cellIndex h y)

/-- Duhamel convolution of the supplied predictable source with the Poisson row. -/
noncomputable def sourceFlow (h : ℝ) (b : Field Ω) (ω : Ω) (t : ℝ) (i : ℤ) : ℝ :=
  ∫ z : SpaceTime, dampedRow h 0 t i z * b ω z.1 z.2 ∂intensity

private theorem measurable_sourceFlow {h : ℝ} (hh : 0 < h) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2)) (t : ℝ) (i : ℤ) :
    Measurable[F.filtration t] (fun ω => sourceFlow h b ω t i) := by
  letI : MeasurableSpace Ω := F.filtration t
  have hm := ((measurable_dampedRow_at hh 0 t i).comp
    (measurable_snd : Measurable (Prod.snd : Ω × SpaceTime → SpaceTime))).mul
      (@measurable_source_before Ω mΩ P F b hb t)
  change Measurable (fun z : Ω × SpaceTime => dampedRow h 0 t i z.2 *
    (if 0 < z.2.1 ∧ z.2.1 < t then b z.1 z.2.1 z.2.2 else 0)) at hm
  have hEq : (fun z : Ω × SpaceTime => dampedRow h 0 t i z.2 *
      (if 0 < z.2.1 ∧ z.2.1 < t then b z.1 z.2.1 z.2.2 else 0)) =
      fun z => dampedRow h 0 t i z.2 * b z.1 z.2.1 z.2.2 := by
    funext z
    by_cases hz : 0 < z.2.1 ∧ z.2.1 < t <;> simp [dampedRow, hz]
  rw [hEq] at hm
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem norm_toLp_of_bound [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ ω, |X ω| ≤ C) : ‖hX.toLp X‖ ≤ C := by
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hC (by
    simpa only [measure_univ, ENNReal.one_rpow, mul_one, one_mul] using
      (eLpNorm_le_of_ae_bound (μ := P) (p := 2) (f := X) (C := C) (Filter.Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs] using hb ω)))

private theorem abs_initialFlow_le {h : ℝ} (hh : 0 < h) (f : ℤ → ℝ) {M : ℝ}
    (hf : ∀ j, |f j| ≤ M) (t : ℝ) (i : ℤ) : |initialFlow h f t i| ≤ M := by
  have hi := (spatialRow_mass hh t i).1
  have hm : Measurable (fun y => spatialRow h t i y * f (cellIndex h y)) :=
    ((measurable_spatialRow hh i).comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_of_countable f).comp (measurable_index h hh))
  have hle (y : ℝ) : ‖spatialRow h t i y * f (cellIndex h y)‖ ≤ M * spatialRow h t i y := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (spatialRow_nonneg hh _ _ _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf _) (spatialRow_nonneg hh _ _ _)
  have hfi := (hi.const_mul M).mono' hm.aestronglyMeasurable (Eventually.of_forall hle)
  change ‖∫ y, spatialRow h t i y * f (cellIndex h y)‖ ≤ M
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hfi.norm (hi.const_mul M) hle).trans_eq ?_)
  rw [integral_const_mul, (spatialRow_mass hh t i).2, mul_one]

private theorem continuousOn_initialFlow {h : ℝ} (hh : 0 < h) (f : ℤ → ℝ) {M : ℝ}
    (hf : ∀ j, |f j| ≤ M) (i : ℤ) :
    ContinuousOn (fun t => initialFlow h f t i) (Ici 0) := by
  intro t ht
  let B := t + 1
  have hB : t < B := lt_add_one t
  have hnear : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] t, s ∈ Ici (0 : ℝ) ∧ s < B :=
    (show ∀ᶠ s in 𝓝[Ici (0 : ℝ)] t, s ∈ Ici (0 : ℝ) from self_mem_nhdsWithin).and
      ((eventually_lt_nhds hB).filter_mono nhdsWithin_le_nhds)
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y => M * Real.exp (B / h ^ 2) * spatialRow h B i y)
  · exact Eventually.of_forall fun s => by
      apply Measurable.aestronglyMeasurable
      exact ((measurable_spatialRow hh i).comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_of_countable f).comp (measurable_index h hh))
  · filter_upwards [hnear] with s hs
    filter_upwards with y
    change |spatialRow h s i y * f (cellIndex h y)| ≤ _
    rw [abs_mul, abs_of_nonneg (spatialRow_nonneg hh _ _ _)]
    calc
      _ ≤ spatialRow h s i y * M := mul_le_mul_of_nonneg_left (hf _) (spatialRow_nonneg hh _ _ _)
      _ ≤ Real.exp (B / h ^ 2) * spatialRow h B i y * M :=
        mul_le_mul_of_nonneg_right (spatialRow_le_of_le_lag hh hs.1 hs.2.le i y)
          ((abs_nonneg _).trans (hf 0))
      _ = _ := by ring
  · exact (spatialRow_mass hh B i).1.const_mul _
  · exact Eventually.of_forall fun y =>
      ((continuousOn_spatialRow h i y) t ht).mul_const _

private theorem source_integrable {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (i : ℤ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {M : ℝ} (hM : ∀ ω t x, |b ω t x| ≤ M) (ω : Ω) :
    Integrable (fun z => dampedRow h 0 t i z * b ω z.1 z.2) intensity := by
  apply ((undampedRow_mass hh ht i).1.const_mul M).mono'
    (((measurable_dampedRow_at hh 0 t i).mul ((hb.mono F.predictable_le le_rfl).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dampedRow_nonneg hh _ _ _ _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _ _ _) (dampedRow_nonneg hh _ _ _ _)

private theorem abs_sourceFlow_le {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (i : ℤ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {M : ℝ} (hM : ∀ ω t x, |b ω t x| ≤ M) (ω : Ω) :
    |sourceFlow h b ω t i| ≤ M * t := by
  change ‖∫ z : SpaceTime, dampedRow h 0 t i z * b ω z.1 z.2 ∂intensity‖ ≤ M * t
  apply (norm_integral_le_integral_norm _).trans
  have H := undampedRow_mass hh ht i
  refine (integral_mono (source_integrable hh ht i b hb hM ω).norm (H.1.const_mul M) ?_).trans_eq ?_
  · intro z
    change ‖dampedRow h 0 t i z * b ω z.1 z.2‖ ≤ M * dampedRow h 0 t i z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dampedRow_nonneg hh _ _ _ _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _ _ _) (dampedRow_nonneg hh _ _ _ _)
  · rw [integral_const_mul, H.2]

private theorem sourceFlow_diff_le {h r t : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (i : ℤ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {M : ℝ} (hM : ∀ ω t x, |b ω t x| ≤ M) (ω : Ω) :
    |sourceFlow h b ω r i - sourceFlow h b ω t i| ≤
      M * ∫ z, |dampedRow h 0 r i z - dampedRow h 0 t i z| ∂intensity := by
  have hri := source_integrable hh hr i b hb hM ω
  have hti := source_integrable hh ht i b hb hM ω
  have hm := (((undampedRow_mass hh hr i).1.sub (undampedRow_mass hh ht i).1).abs).const_mul M
  unfold sourceFlow
  rw [← integral_sub hri hti, ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hri.sub hti).norm hm ?_)
  intro z
  dsimp only
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM _ _ _) (abs_nonneg _)

private noncomputable def dataLp [IsProbabilityMeasure P] {h : ℝ} (hh : 0 < h) (a : ℝ)
    (f : ℤ → ℝ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {Mf Mb : ℝ} (hf : ∀ j, |f j| ≤ Mf) (hM : ∀ ω t x, |b ω t x| ≤ Mb)
    (t : ℝ≥0) (i : ℤ) : Lp ℝ 2 P := by
  let D := fun ω => Real.exp (-a * t) * (initialFlow h f t i + sourceFlow h b ω t i)
  have hm := (measurable_sourceFlow hh b hb t i).mono (F.filtration.le _) le_rfl
  have hD : Measurable D := (hm.const_add _).const_mul _
  have hbound (ω : Ω) : |D ω| ≤ Real.exp (-a * t) * (Mf + Mb * t) := by
    rw [show |D ω| = Real.exp (-a * t) * |initialFlow h f t i + sourceFlow h b ω t i| by
      dsimp [D]; rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (abs_initialFlow_le hh f hf t i) (abs_sourceFlow_le hh t.property i b hb hM ω)))
      (Real.exp_pos _).le
  exact (MemLp.of_bound hD.aestronglyMeasurable (Real.exp (-a * t) * (Mf + Mb * t)) (Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs] using hbound ω)).toLp D

private theorem dataLp_ae [IsProbabilityMeasure P] {h : ℝ} (hh : 0 < h) (a : ℝ)
    (f : ℤ → ℝ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {Mf Mb : ℝ} (hf : ∀ j, |f j| ≤ Mf) (hM : ∀ ω t x, |b ω t x| ≤ Mb)
    (t : ℝ≥0) (i : ℤ) :
    (dataLp hh a f b hb hf hM t i : Ω → ℝ) =ᵐ[P]
      fun ω => Real.exp (-a * t) * (initialFlow h f t i + sourceFlow h b ω t i) :=
  by unfold dataLp; exact MemLp.coeFn_toLp _

private theorem norm_Lp_of_ae_bound [IsProbabilityMeasure P] (X : Lp ℝ 2 P)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ ω ∂P, |X ω| ≤ C) : ‖X‖ ≤ C := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal hC (by
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
      (eLpNorm_le_of_ae_bound (μ := P) (p := 2) (f := (X : Ω → ℝ)) (C := C)
        (hb.mono fun ω h => by simpa only [Real.norm_eq_abs] using h)))

private theorem norm_dataLp_le [IsProbabilityMeasure P] {h a : ℝ} (hh : 0 < h) (ha : 0 < a)
    (f : ℤ → ℝ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {Mf Mb : ℝ} (hf : ∀ j, |f j| ≤ Mf) (hMb : 0 ≤ Mb) (hM : ∀ ω t x, |b ω t x| ≤ Mb)
    (t : ℝ≥0) (i : ℤ) :
    ‖dataLp hh a f b hb hf hM t i‖ ≤ Mf + Mb / a := by
  have hMf := (abs_nonneg _).trans (hf 0)
  apply norm_Lp_of_ae_bound _ (by positivity)
  filter_upwards [dataLp_ae hh a f b hb hf hM t i] with ω hω
  rw [hω, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have htime : Real.exp (-a * t) * (t : ℝ) ≤ a⁻¹ := by
    rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have H := Real.add_one_le_exp (a * (t : ℝ))
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ ha).2 (by linarith)
  calc
    _ ≤ Real.exp (-a * t) * (Mf + Mb * t) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (add_le_add (abs_initialFlow_le hh f hf t i) (abs_sourceFlow_le hh t.property i b hb hM ω)))
        (Real.exp_pos _).le
    _ = Real.exp (-a * t) * Mf + Mb * (Real.exp (-a * t) * t) := by ring
    _ ≤ _ := add_le_add
      (mul_le_of_le_one_left hMf (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) t.property)))
      (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left htime hMb)

private theorem continuous_dataLp [IsProbabilityMeasure P] {h : ℝ} (hh : 0 < h) (a : ℝ)
    (f : ℤ → ℝ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {Mf Mb : ℝ} (hf : ∀ j, |f j| ≤ Mf) (hMb : 0 ≤ Mb) (hM : ∀ ω t x, |b ω t x| ≤ Mb) (i : ℤ) :
    Continuous (fun t => dataLp hh a f b hb hf hM t i) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  let B (s : ℝ≥0) :=
    Real.exp (-a * s) * (|initialFlow h f s i - initialFlow h f t i| +
      Mb * ∫ z, |dampedRow h 0 s i z - dampedRow h 0 t i z| ∂intensity) +
      |Real.exp (-a * s) - Real.exp (-a * t)| * (Mf + Mb * t)
  have hinit : Tendsto (fun s : ℝ≥0 => initialFlow h f s i) (𝓝 t)
      (𝓝 (initialFlow h f t i)) :=
    ((continuousOn_initialFlow hh f hf i) t t.property).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within NNReal.toReal
        (NNReal.continuous_coe.continuousAt.tendsto)
        (Eventually.of_forall fun s : ℝ≥0 => s.property))
  have hrow := (tendsto_dampedRow_abs_diff hh (a := 0) le_rfl t i).comp
    (NNReal.continuous_coe.continuousAt (x := t).tendsto)
  have he : Continuous (fun s : ℝ≥0 => Real.exp (-a * s)) :=
    Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
  have hlim : Tendsto B (𝓝 t) (𝓝 0) := by
    have H := ((he.continuousAt (x := t).tendsto).mul
      ((hinit.sub_const (initialFlow h f t i)).abs.add (hrow.const_mul Mb))).add
      (((he.continuousAt (x := t).tendsto).sub_const (Real.exp (-a * t))).abs.mul_const (Mf + Mb * t))
    simpa only [B, Function.comp_def, sub_self, abs_zero, mul_zero, add_zero, zero_mul] using H
  apply squeeze_zero (fun _ => dist_nonneg) _ hlim
  intro s
  rw [dist_eq_norm]
  have hMf := (abs_nonneg _).trans (hf 0)
  have hB : 0 ≤ B s := by dsimp [B]; positivity
  apply norm_Lp_of_ae_bound _ hB
  filter_upwards [Lp.coeFn_sub (dataLp hh a f b hb hf hM s i) (dataLp hh a f b hb hf hM t i),
    dataLp_ae hh a f b hb hf hM s i, dataLp_ae hh a f b hb hf hM t i] with ω hd hωs hωt
  rw [hd, Pi.sub_apply, hωs, hωt]
  let D := fun s : ℝ≥0 => initialFlow h f s i + sourceFlow h b ω s i
  let e := fun s : ℝ≥0 => Real.exp (-a * s)
  change |e s * D s - e t * D t| ≤ B s
  rw [show e s * D s - e t * D t = e s * (D s - D t) + (e s - e t) * D t by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  dsimp only [B]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    dsimp [D]
    rw [show initialFlow h f s i + sourceFlow h b ω s i -
        (initialFlow h f t i + sourceFlow h b ω t i) =
      (initialFlow h f s i - initialFlow h f t i) + (sourceFlow h b ω s i - sourceFlow h b ω t i) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left
      (sourceFlow_diff_le hh s.property t.property i b hb hM ω) _)
  · exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (abs_initialFlow_le hh f hf t i) (abs_sourceFlow_le hh t.property i b hb hM ω)))
      (abs_nonneg _)

private noncomputable def noiseArg [IsProbabilityMeasure P] {h a : ℝ} (hh : 0 < h) (ha : 0 < a)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    {M : ℝ} (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    (t : ℝ≥0) (i : ℤ) : PredictableL2 F := by
  let K := dampedRow h a t i
  have hm := (dampedRow_predictable (F := F) hh a t i).mul hc
  refine ⟨fun z => K z.2 * c z, hm, ?_⟩
  apply (memLp_two_iff_integrable_sq (hm.mono F.predictable_le le_rfl).aestronglyMeasurable).2
  simp only [mul_pow]
  exact (integral_noise_weight_mul_le (fun p => K p ^ 2) ((measurable_dampedRow_at hh a t i).pow_const 2)
    (fun _ => sq_nonneg _) (dampedRow_sq_gain hh ha t.property i).1 _ ((hc.mono F.predictable_le le_rfl).pow_const 2)
    (fun _ => sq_nonneg _) hi hb).1

private theorem noise_norm_le [IsProbabilityMeasure P] (W : WhiteNoise F)
    {h a : ℝ} (hh : 0 < h) (ha : 0 < a)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    (t : ℝ≥0) (i : ℤ) :
    ‖W.walshIntegral.integral (noiseArg hh ha c hc hi hb t i)‖ ≤ Real.sqrt (M * (2 * a * h)⁻¹) := by
  apply Real.le_sqrt_of_sq_le
  rw [← dist_zero_right, dist_sq_L2_eq_integral]
  have he : (∫ ω, ((W.walshIntegral.integral (noiseArg hh ha c hc hi hb t i)) ω -
      (0 : Lp ℝ 2 P) ω) ^ 2 ∂P) =
      ∫ ω, (W.walshIntegral.integral (noiseArg hh ha c hc hi hb t i) ω) ^ 2 ∂P := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    simp
  rw [he, W.integral_sq_walshIntegral]
  change (∫ z, (dampedRow h a t i z.2 * c z) ^ 2 ∂noiseProductMeasure P) ≤ _
  simp only [mul_pow]
  exact (integral_noise_weight_mul_le _ ((measurable_dampedRow_at hh a t i).pow_const 2)
    (fun _ => sq_nonneg _) (dampedRow_sq_gain hh ha t.property i).1 _ ((hc.mono F.predictable_le le_rfl).pow_const 2)
    (fun _ => sq_nonneg _) hi hb).2.trans
      (mul_le_mul_of_nonneg_left (dampedRow_sq_gain hh ha t.property i).2 hM)

private theorem continuous_noiseLp [IsProbabilityMeasure P] (W : WhiteNoise F)
    {h a : ℝ} (hh : 0 < h) (ha : 0 < a)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    {M : ℝ} (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M) (i : ℤ) :
    Continuous (fun t : ℝ≥0 => W.walshIntegral.integral (noiseArg hh ha c hc hi hb t i)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  let b (r : ℝ≥0) := M * ∫ z, (dampedRow h a r i z - dampedRow h a t i z) ^ 2 ∂intensity
  have H := (tendsto_dampedRow_sq_diff hh ha t i).const_mul M
  have H' : Tendsto (fun r => Real.sqrt (b r)) (𝓝 t) (𝓝 0) := by
    have H0 : Tendsto b (𝓝 t) (𝓝 0) := by simpa only [b, mul_zero] using H
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp H0
  apply squeeze_zero (fun _ => dist_nonneg) _ H'
  intro r
  apply Real.le_sqrt_of_sq_le
  rw [dist_sq_L2_eq_integral, W.integral_sq_sub_walshIntegral]
  change (∫ z, (dampedRow h a r i z.2 * c z - dampedRow h a t i z.2 * c z) ^ 2
    ∂noiseProductMeasure P) ≤ b r
  simp only [← sub_mul, mul_pow]
  let w := fun z => (dampedRow h a r i z - dampedRow h a t i z) ^ 2
  have hw := ((measurable_dampedRow_at hh a r i).sub (measurable_dampedRow_at hh a t i)).pow_const 2
  have hwi : Integrable w intensity := by
    apply (((dampedRow_sq_gain hh ha r.property i).1.add
      (dampedRow_sq_gain hh ha t.property i).1).const_mul 2).mono' hw.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp [w]
      nlinarith [sq_nonneg (dampedRow h a r i z + dampedRow h a t i z)]
  exact (integral_noise_weight_mul_le w hw (fun _ => sq_nonneg _) hwi _
    ((hc.mono F.predictable_le le_rfl).pow_const 2) (fun _ => sq_nonneg _) hi hb).2

private theorem walsh_noiseArg_ae [IsProbabilityMeasure P] (W : WhiteNoise F)
    {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (c : Ω × SpaceTime → ℝ)
    (hc : Measurable[F.predictable] c) (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    {M : ℝ} (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M) (t : ℝ≥0) (i : ℤ) :
    W.walshProcess (noiseArg hh ha c hc hi hb t i) t =ᵐ[P]
      (W.walshIntegral.integral (noiseArg hh ha c hc hi hb t i) : Ω → ℝ) := by
  let g := noiseArg hh ha c hc hi hb t i
  have hval : (g.restrictTime t).val = g.val := by
    funext z
    change (timeCut Ω t).indicator g.val z = g.val z
    by_cases hz : z ∈ timeCut Ω t
    · exact indicator_of_mem hz _
    · have hn : ¬(0 < z.2.1 ∧ z.2.1 < (t : ℝ)) := fun hp =>
        hz ⟨mem_univ _, ⟨hp.1, hp.2.le⟩, mem_univ _⟩
      rw [indicator_of_notMem hz]
      change 0 = dampedRow h a t i z.2 * c z
      rw [dampedRow, if_neg hn, zero_mul]
  have he : g.restrictTime t = g := PredictableL2.mk.injEq .. |>.mpr hval
  simpa only [g, he] using W.walshProcess_ae_eq g t

/-- A bounded Lipschitz coefficient is not needed. The time-damped nonlinear
coefficient inherits the original Lipschitz constant and vanishes at zero. -/
private noncomputable def scaledCoeff (a : ℝ) (σ : ℝ → ℝ) (v : Field Ω)
    (z : Ω × SpaceTime) : ℝ :=
  let s := max z.2.1 0
  Real.exp (-(a * s)) * σ (Real.exp (a * s) * v z.1 z.2.1 z.2.2)

private theorem predictable_scaledCoeff {a : ℝ} {σ : ℝ → ℝ} (hσ : Continuous σ)
    (v : BoundedPredictableField F) :
    Measurable[F.predictable] (scaledCoeff a σ v.val) := by
  have hm : Measurable[F.predictable] (fun z : Ω × SpaceTime => max z.2.1 0) :=
    predictable_causalWeight (measurable_fst.max measurable_const) (fun _ h => max_eq_right h)
  have ht := (measurable_const (a := a)).mul hm
  exact ht.neg.exp.mul (hσ.measurable.comp (ht.exp.mul v.predictable))

omit mΩ in
private theorem abs_scaledCoeff_sub {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (a : ℝ) (u v : Field Ω) (z : Ω × SpaceTime) :
    |scaledCoeff a σ u z - scaledCoeff a σ v z| ≤ (L : ℝ) * |u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2| := by
  let s := max z.2.1 0
  let d := Real.exp (a * s)
  let x := u z.1 z.2.1 z.2.2
  let y := v z.1 z.2.1 z.2.2
  have hd : 0 < d := Real.exp_pos _
  change |Real.exp (-(a * s)) * σ (d * x) - Real.exp (-(a * s)) * σ (d * y)| ≤ _
  rw [← mul_sub, Real.exp_neg]
  change |d⁻¹ * (σ (d * x) - σ (d * y))| ≤ (L : ℝ) * |x - y|
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hd.le)]
  have H := hσ.dist_le_mul (d * x) (d * y)
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hd.le] at H
  exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hd.le)).trans_eq (by field_simp [hd.ne'])

private theorem integral_scaledCoeff_sub {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (a : ℝ) (u v : BoundedPredictableField F) (p : SpaceTime) :
    Integrable (fun ω => (scaledCoeff a σ u.val (ω, p) - scaledCoeff a σ v.val (ω, p)) ^ 2) P ∧
      (∫ ω, (scaledCoeff a σ u.val (ω, p) - scaledCoeff a σ v.val (ω, p)) ^ 2 ∂P) ≤
        (L : ℝ) ^ 2 * dist (u.atLp p) (v.atLp p) ^ 2 := by
  have hi := (((u.squareIntegrable p).sub (v.squareIntegrable p)).integrable_sq).const_mul ((L : ℝ) ^ 2)
  have hm := (((predictable_scaledCoeff (a := a) hσ.continuous u).sub
    (predictable_scaledCoeff (a := a) hσ.continuous v)).mono F.predictable_le le_rfl).comp
      (show Measurable (fun ω : Ω => (ω, p)) from measurable_id.prodMk measurable_const)
  have hb (ω : Ω) : (scaledCoeff a σ u.val (ω, p) - scaledCoeff a σ v.val (ω, p)) ^ 2 ≤
      (L : ℝ) ^ 2 * (u.val ω p.1 p.2 - v.val ω p.1 p.2) ^ 2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (abs_scaledCoeff_sub hσ a u.val v.val (ω, p)) 2
    rw [sq_abs, mul_pow, sq_abs] at H
    exact H
  have hg := hi.mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
    simpa only [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)] using hb ω)
  refine ⟨hg, (integral_mono hg hi hb).trans_eq ?_⟩
  rw [integral_const_mul, dist_sq_L2_eq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards [u.atLp_ae p, v.atLp_ae p] with ω hω hω'
  rw [hω, hω', Pi.sub_apply]

private theorem integral_scaledCoeff_sq [IsProbabilityMeasure P] {L : ℝ≥0}
    {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) (hzero : σ 0 = 0)
    (a : ℝ) (u : BoundedPredictableField F) (p : SpaceTime) :
    Integrable (fun ω => scaledCoeff a σ u.val (ω, p) ^ 2) P ∧
      (∫ ω, scaledCoeff a σ u.val (ω, p) ^ 2 ∂P) ≤ (L : ℝ) ^ 2 * ‖u.atLp p‖ ^ 2 := by
  have H := integral_scaledCoeff_sub hσ a u BoundedPredictableField.zero p
  rw [BoundedPredictableField.zero_atLp, dist_zero_right] at H
  simpa only [scaledCoeff, BoundedPredictableField.zero, mul_zero, hzero, sub_zero] using H

private noncomputable def sitePaste (h : ℝ) (Y : ℤ → Field Ω) : Field Ω :=
  fun ω t x => if 0 < t then Y (cellIndex h x) ω t 0 else 0

private theorem predictable_sitePaste {h : ℝ} (hh : 0 < h) (Y : ℤ → Field Ω)
    (hY : ∀ i, Measurable[F.predictable] (fun z : Ω × SpaceTime => Y i z.1 z.2.1 z.2.2)) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => sitePaste h Y z.1 z.2.1 z.2.2) := by
  have hsite (i : ℤ) : Measurable[F.predictable] (fun z : Ω × SpaceTime => Y i z.1 z.2.1 0) :=
    (hY i).comp (predictable_spatialRelabel (F := F) (q := fun _ => 0) measurable_const)
  intro B hB
  let S : Set (Ω × SpaceTime) := {z | 0 < z.2.1 ∧ z.2 ∈ (univ : Set SpaceTime)}
  let U (i : ℤ) := cellSlice Ω h i ∩ (fun z : Ω × SpaceTime => Y i z.1 z.2.1 0) ⁻¹' B
  have hU (i : ℤ) : MeasurableSet[F.predictable] (U i) :=
    (predictable_cellSlice F h i).inter (hsite i hB)
  classical
  have heq : (fun z : Ω × SpaceTime => sitePaste h Y z.1 z.2.1 z.2.2) ⁻¹' B =
      (⋃ i, U i) ∪ (if (0 : ℝ) ∈ B then Sᶜ else ∅) := by
    ext z
    by_cases hz : 0 < z.2.1
    · have he : (∃ i, z ∈ U i) ↔ Y (cellIndex h z.2.2) z.1 z.2.1 0 ∈ B := by
        constructor
        · rintro ⟨i, hi, hval⟩
          have hk := (mem_cell_iff_index hh i z.2.2).mp hi.2.2
          rwa [hk]
        · intro hval
          exact ⟨cellIndex h z.2.2,
            ⟨mem_univ _, hz, (mem_cell_iff_index hh _ _).mpr rfl⟩, hval⟩
      by_cases h0 : (0 : ℝ) ∈ B <;> simp [sitePaste, hz, S, he, h0]
    · by_cases h0 : (0 : ℝ) ∈ B <;> simp [sitePaste, S, U, cellSlice, hz, h0]
  rw [heq]
  refine @MeasurableSet.union _ F.predictable _ _ (@MeasurableSet.iUnion _ _ F.predictable _ _ hU) ?_
  split_ifs
  · exact (F.predictable_spaceTime MeasurableSet.univ).compl
  · exact @MeasurableSet.empty _ F.predictable

private theorem exists_siteUpdate [IsProbabilityMeasure P] (W : WhiteNoise F)
    {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (f : ℤ → ℝ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {Mf Mb : ℝ} (hf : ∀ j, |f j| ≤ Mf) (hMb : 0 ≤ Mb) (hM : ∀ ω t x, |b ω t x| ≤ Mb)
    (c : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c)
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    {M : ℝ} (hC : 0 ≤ M) (hcb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M) :
    ∃ v : BoundedPredictableField F,
      (∀ ω t x, t ≤ 0 → v.val ω t x = 0) ∧
      (∀ ω t x y, cellIndex h x = cellIndex h y → v.val ω t x = v.val ω t y) ∧
      ∀ (t : ℝ≥0) x, 0 < t →
        v.atLp (t, x) = dataLp hh a f b hb hf hM t (cellIndex h x) +
          W.walshIntegral.integral (noiseArg hh ha c hc hi hcb t (cellIndex h x)) := by
  let A (i : ℤ) (t : ℝ≥0) := dataLp hh a f b hb hf hM t i +
    W.walshIntegral.integral (noiseArg hh ha c hc hi hcb t i)
  let X (i : ℤ) (t : ℝ≥0) (ω : Ω) :=
    Real.exp (-a * t) * (initialFlow h f t i + sourceFlow h b ω t i) +
      W.walshProcess (noiseArg hh ha c hc hi hcb t i) t ω
  have hAc (i : ℤ) : Continuous (A i) :=
    (continuous_dataLp hh a f b hb hf hMb hM i).add (continuous_noiseLp W hh ha c hc hi hcb i)
  have hXm (i : ℤ) (t : ℝ≥0) : Measurable[F.filtration (t : ℝ)] (X i t) :=
    (((measurable_sourceFlow hh b hb t i).const_add _).const_mul _).add
      stronglyMeasurable_condExp.measurable
  have hX (i : ℤ) (t : ℝ≥0) : X i t =ᵐ[P] (A i t : Ω → ℝ) := by
    filter_upwards [Lp.coeFn_add (dataLp hh a f b hb hf hM t i)
      (W.walshIntegral.integral (noiseArg hh ha c hc hi hcb t i)),
      dataLp_ae hh a f b hb hf hM t i, walsh_noiseArg_ae W hh ha c hc hi hcb t i] with ω hω hD hN
    change _ = ((dataLp hh a f b hb hf hM t i) + _) ω
    rw [hω, Pi.add_apply, hD, ← hN]
  choose Y hYm hY₀ hY using fun i : ℤ =>
    F.exists_predictable_version_of_continuous_L2 (fun p => A i p.1)
      ((hAc i).comp continuous_fst) (fun p => X i p.1) (fun p => hXm i p.1) (fun p => hX i p.1)
  let V := sitePaste h Y
  have hVm : Measurable[F.predictable] (fun z : Ω × SpaceTime => V z.1 z.2.1 z.2.2) :=
    predictable_sitePaste hh Y hYm
  have hVpos (t : ℝ≥0) (x : ℝ) (ht : 0 < t) :
      (fun ω => V ω t x) =ᵐ[P] (A (cellIndex h x) t : Ω → ℝ) := by
    simpa only [V, sitePaste, if_pos (show (0 : ℝ) < t from ht)] using hY (cellIndex h x) (t, 0) ht
  have hiV (p : SpaceTime) : MemLp (fun ω => V ω p.1 p.2) 2 P := by
    by_cases ht : 0 < p.1
    · have he : (↑(p.1.toNNReal) : ℝ) = p.1 := Real.coe_toNNReal _ ht.le
      have Ha := hVpos p.1.toNNReal p.2 (Real.toNNReal_pos.mpr ht)
      rw [he] at Ha
      exact MemLp.ae_eq Ha.symm (Lp.memLp (A (cellIndex h p.2) p.1.toNNReal))
    · simpa only [V, sitePaste, if_neg ht] using (MemLp.zero : MemLp (0 : Ω → ℝ) 2 P)
  have hposLp (t : ℝ≥0) x (ht : 0 < t) : (hiV (t, x)).toLp _ = A (cellIndex h x) t :=
    Lp.ext ((hiV (t, x)).coeFn_toLp.trans (hVpos t x ht))
  have hMf := (abs_nonneg _).trans (hf 0)
  let D := Mf + Mb / a + Real.sqrt (M * (2 * a * h)⁻¹)
  have hu : ∀ p, ‖(hiV p).toLp (fun ω => V ω p.1 p.2)‖ ≤ D := by
    intro p
    by_cases ht : 0 < p.1
    · have he : (↑(p.1.toNNReal) : ℝ) = p.1 := Real.coe_toNNReal _ ht.le
      have Hp := hposLp p.1.toNNReal p.2 (Real.toNNReal_pos.mpr ht)
      have Hp' : (hiV p).toLp (fun ω => V ω p.1 p.2) = A (cellIndex h p.2) p.1.toNNReal := by
        simpa only [he, Prod.mk.eta] using Hp
      rw [Hp']
      exact (norm_add_le _ _).trans (add_le_add
        (norm_dataLp_le hh ha f b hb hf hMb hM _ _) (noise_norm_le W hh ha c hc hi hC hcb _ _))
    · have he : (hiV p).toLp (fun ω => V ω p.1 p.2) = 0 :=
        Lp.ext ((hiV p).coeFn_toLp.trans
          ((show (fun ω => V ω p.1 p.2) =ᵐ[P] (0 : Ω → ℝ) from
            Eventually.of_forall fun _ => if_neg ht).trans (Lp.coeFn_zero ℝ 2 P).symm))
      rw [he, norm_zero]
      dsimp [D]
      positivity
  exact ⟨⟨V, hVm, hiV, ⟨D, hu⟩⟩, fun _ _ _ ht => if_neg (not_lt_of_ge ht),
    fun _ _ _ _ he => by simp only [V, sitePaste, he], hposLp⟩

private theorem noise_difference_le [IsProbabilityMeasure P] (W : WhiteNoise F)
    {h a : ℝ} (hh : 0 < h) (ha : 0 < a)
    (c d : Ω × SpaceTime → ℝ) (hc : Measurable[F.predictable] c) (hd : Measurable[F.predictable] d)
    (hi : ∀ p, Integrable (fun ω => c (ω, p) ^ 2) P)
    (hj : ∀ p, Integrable (fun ω => d (ω, p) ^ 2) P)
    {M N B : ℝ} (hb : ∀ p, (∫ ω, c (ω, p) ^ 2 ∂P) ≤ M)
    (hbd : ∀ p, (∫ ω, d (ω, p) ^ 2 ∂P) ≤ N)
    (hB : 0 ≤ B) (hbi : ∀ p, Integrable (fun ω => (c (ω, p) - d (ω, p)) ^ 2) P)
    (hB' : ∀ p, (∫ ω, (c (ω, p) - d (ω, p)) ^ 2 ∂P) ≤ B) (t : ℝ≥0) (i : ℤ) :
    dist (W.walshIntegral.integral (noiseArg hh ha c hc hi hb t i))
      (W.walshIntegral.integral (noiseArg hh ha d hd hj hbd t i)) ^ 2 ≤ B * (2 * a * h)⁻¹ := by
  rw [dist_sq_L2_eq_integral, W.integral_sq_sub_walshIntegral]
  change (∫ z, (dampedRow h a t i z.2 * c z - dampedRow h a t i z.2 * d z) ^ 2
    ∂noiseProductMeasure P) ≤ _
  simp only [← mul_sub, mul_pow]
  exact (integral_noise_weight_mul_le _ ((measurable_dampedRow_at hh a t i).pow_const 2)
    (fun _ => sq_nonneg _) (dampedRow_sq_gain hh ha t.property i).1 _
    (((hc.sub hd).mono F.predictable_le le_rfl).pow_const 2) (fun _ => sq_nonneg _) hbi hB').2.trans
      (mul_le_mul_of_nonneg_left (dampedRow_sq_gain hh ha t.property i).2 hB)

set_option maxHeartbeats 800000 in
private theorem exists_scaledLattice [IsProbabilityMeasure P] (W : WhiteNoise F)
    {h : ℝ} (hh : 0 < h) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) (hzero : σ 0 = 0)
    (f : ℤ → ℝ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {Mf Mb : ℝ} (hf : ∀ j, |f j| ≤ Mf) (hMb : 0 ≤ Mb) (hM : ∀ ω t x, |b ω t x| ≤ Mb) :
    ∃ a > 0, ∃ u : BoundedPredictableField F,
      (∀ ω t x, t ≤ 0 → u.val ω t x = 0) ∧
      (∀ ω t x y, cellIndex h x = cellIndex h y → u.val ω t x = u.val ω t y) ∧
      ∀ (t : ℝ≥0) x, 0 < t → ∃ g : PredictableL2 F,
        (∀ z, g.val z = dampedRow h a t (cellIndex h x) z.2 * scaledCoeff a σ u.val z) ∧
        ∀ᵐ ω ∂P, u.val ω t x =
          Real.exp (-a * t) * (initialFlow h f t (cellIndex h x) +
            sourceFlow h b ω t (cellIndex h x)) + W.walshIntegral.integral g ω := by
  classical
  let a : ℝ := (2 * (L : ℝ) ^ 2 + 1) / h
  have ha : 0 < a := by dsimp [a]; positivity
  let d (u : BoundedPredictableField F) := Classical.choose u.bounded
  have hd (u : BoundedPredictableField F) (p : SpaceTime) : ‖u.atLp p‖ ≤ d u :=
    Classical.choose_spec u.bounded p
  have hd₀ (u : BoundedPredictableField F) : 0 ≤ d u := (norm_nonneg _).trans (hd u (0, 0))
  let C (u : BoundedPredictableField F) := (L : ℝ) ^ 2 * d u ^ 2
  let c (u : BoundedPredictableField F) := scaledCoeff a σ u.val
  have hc (u : BoundedPredictableField F) : Measurable[F.predictable] (c u) :=
    predictable_scaledCoeff (a := a) hσ.continuous u
  have hi (u : BoundedPredictableField F) (p : SpaceTime) :
      Integrable (fun ω => c u (ω, p) ^ 2) P := (integral_scaledCoeff_sq hσ hzero a u p).1
  have hm (u : BoundedPredictableField F) (p : SpaceTime) :
      (∫ ω, c u (ω, p) ^ 2 ∂P) ≤ C u :=
    ((integral_scaledCoeff_sq hσ hzero a u p).2).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hd u p) 2) (sq_nonneg _))
  choose Φ hΦzero hΦgrid hΦpos using fun u : BoundedPredictableField F =>
    exists_siteUpdate W hh ha f b hb hf hMb hM (c u) (hc u) (hi u)
      (show 0 ≤ C u from mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hm u)
  have hcontract (u v : BoundedPredictableField F) (R : ℝ)
      (hR : ∀ p, dist (u.atLp p) (v.atLp p) ≤ R) (p : SpaceTime) :
      dist ((Φ u).atLp p) ((Φ v).atLp p) ≤ R / 2 := by
    have hR₀ := dist_nonneg.trans (hR p)
    by_cases ht : 0 < p.1
    · let t := p.1.toNNReal
      have ht' : 0 < t := Real.toNNReal_pos.mpr ht
      have he : (t : ℝ) = p.1 := Real.coe_toNNReal _ ht.le
      have hu := hΦpos u t p.2 ht'
      have hv := hΦpos v t p.2 ht'
      change (Φ u).atLp ((t : ℝ), p.2) = _ at hu
      change (Φ v).atLp ((t : ℝ), p.2) = _ at hv
      rw [he, Prod.mk.eta] at hu hv
      rw [hu, hv, dist_add_left]
      apply le_of_sq_le_sq _ (by positivity : 0 ≤ R / 2)
      have H := noise_difference_le W hh ha (c u) (c v) (hc u) (hc v) (hi u) (hi v) (hm u) (hm v)
        (show 0 ≤ (L : ℝ) ^ 2 * R ^ 2 by positivity)
        (fun p => (integral_scaledCoeff_sub hσ a u v p).1)
        (fun p => ((integral_scaledCoeff_sub hσ a u v p).2).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hR p) 2) (sq_nonneg _)))
        t (cellIndex h p.2)
      apply H.trans
      have hq : (L : ℝ) ^ 2 * (2 * a * h)⁻¹ ≤ 1 / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have hA : a * h = 2 * (L : ℝ) ^ 2 + 1 := by dsimp [a]; field_simp [hh.ne']
        rw [mul_assoc, hA]
        linarith
      calc
        _ = ((L : ℝ) ^ 2 * (2 * a * h)⁻¹) * R ^ 2 := by ring
        _ ≤ (1 / 4) * R ^ 2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
        _ = _ := by ring
    · have heq : (Φ u).atLp p = (Φ v).atLp p := by
        apply Lp.ext
        filter_upwards [(Φ u).atLp_ae p, (Φ v).atLp_ae p] with ω hu hv
        rw [hu, hv, hΦzero u ω _ _ (le_of_not_gt ht), hΦzero v ω _ _ (le_of_not_gt ht)]
      rw [heq, dist_self]
      positivity
  obtain ⟨u, hu⟩ := BoundedPredictableField.exists_fixedPoint Φ hcontract
  let v := Φ u
  have hv (p : SpaceTime) : (Φ v).atLp p = v.atLp p := by
    have H := hcontract v u 0 (fun q => by change dist ((Φ u).atLp q) (u.atLp q) ≤ 0; rw [hu, dist_self]) p
    exact dist_eq_zero.mp (le_antisymm (by simpa only [zero_div] using H) dist_nonneg)
  refine ⟨a, ha, v, hΦzero u, hΦgrid u, ?_⟩
  intro t x ht
  let g := noiseArg hh ha (c v) (hc v) (hi v) (hm v) t (cellIndex h x)
  refine ⟨g, fun _ => rfl, ?_⟩
  have H := (hv (t, x)).symm.trans (hΦpos v t x ht)
  change v.atLp (t, x) = dataLp hh a f b hb hf hM t (cellIndex h x) + W.walshIntegral.integral g at H
  filter_upwards [v.atLp_ae (t, x), Lp.coeFn_add (dataLp hh a f b hb hf hM t (cellIndex h x))
    (W.walshIntegral.integral g), dataLp_ae hh a f b hb hf hM t (cellIndex h x)] with ω hw hm hdata
  rw [← hw, H, hm, Pi.add_apply, hdata]

private noncomputable def initialSlice (h : ℝ) (f : ℤ → ℝ) (t x : ℝ) : ℝ :=
  if t = 0 then f (cellIndex h x) else 0

private theorem predictable_initialSlice {h : ℝ} (hh : 0 < h) (f : ℤ → ℝ) :
    Measurable[F.predictable] (fun z : Ω × SpaceTime => initialSlice h f z.2.1 z.2.2) := by
  intro B hB
  classical
  let A (C : Set ℝ) : Set (Ω × SpaceTime) := univ ×ˢ ({0} ×ˢ C)
  have hA (C : Set ℝ) (hC : MeasurableSet C) : MeasurableSet[F.predictable] (A C) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨univ, C, MeasurableSet.univ, hC, rfl⟩)
  have he : (fun z : Ω × SpaceTime => initialSlice h f z.2.1 z.2.2) ⁻¹' B =
      A ((f ∘ cellIndex h) ⁻¹' B) ∪ (if (0 : ℝ) ∈ B then (A univ)ᶜ else ∅) := by
    ext z
    by_cases ht : z.2.1 = 0 <;> by_cases h0 : (0 : ℝ) ∈ B <;> simp [initialSlice, A, ht, h0]
  rw [he]
  refine @MeasurableSet.union _ F.predictable _ _
    (hA _ (((measurable_of_countable f).comp (measurable_index h hh)) hB)) ?_
  split_ifs
  · exact (hA _ MeasurableSet.univ).compl
  · exact @MeasurableSet.empty _ F.predictable

/-- Pointwise mild identities and locally uniform second moments on the whole lattice. -/
def IsLatticeMild [IsProbabilityMeasure P] (W : WhiteNoise F) (h : ℝ)
    (σ : ℝ → ℝ) (f : ℤ → ℝ) (b u : Field Ω) : Prop :=
      Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) ∧
      (∀ ω t x y, cellIndex h x = cellIndex h y → u ω t x = u ω t y) ∧
      (∀ ω x, u ω 0 x = f (cellIndex h x)) ∧
      (∀ T ≥ 0, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x,
        Integrable (fun ω => u ω t x ^ 2) P ∧ (∫ ω, u ω t x ^ 2 ∂P) ≤ C) ∧
      ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
        (∀ z, g.val z = dampedRow h 0 t (cellIndex h x) z.2 * σ (u z.1 z.2.1 z.2.2)) ∧
        ∀ᵐ ω ∂P, u ω t x = initialFlow h f t (cellIndex h x) + sourceFlow h b ω t (cellIndex h x) +
          W.walshIntegral.integral g ω

set_option maxHeartbeats 900000 in
/-- A common-noise mild solution on the whole lattice for a globally Lipschitz
coefficient vanishing at zero, bounded initial data, and a bounded predictable source.
The source can be the spatial extension of a prescribed site process. -/
theorem exists_latticeMild [IsProbabilityMeasure P] (W : WhiteNoise F)
    {h : ℝ} (hh : 0 < h) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) (hzero : σ 0 = 0)
    (f : ℤ → ℝ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {Mf Mb : ℝ} (hf : ∀ j, |f j| ≤ Mf) (hMb : 0 ≤ Mb) (hM : ∀ ω t x, |b ω t x| ≤ Mb) :
    ∃ u : Field Ω, IsLatticeMild W h σ f b u := by
  obtain ⟨a, ha, v, hv₀, hvgrid, hv⟩ := exists_scaledLattice W hh hσ hzero f b hb hf hMb hM
  let u : Field Ω := fun ω t x => Real.exp (a * max t 0) * v.val ω t x + initialSlice h f t x
  have ht : Measurable[F.predictable] (fun z : Ω × SpaceTime => max z.2.1 0) :=
    predictable_causalWeight (measurable_fst.max measurable_const) (fun _ hz => max_eq_right hz)
  refine ⟨u, ((measurable_const.mul ht).exp.mul v.predictable).add (predictable_initialSlice hh f),
    ?_, ?_, ?_, ?_⟩
  · intro ω t x y hy
    simp only [u, hvgrid ω t x y hy, initialSlice, hy]
  · intro ω x
    simp [u, initialSlice, hv₀ ω 0 x le_rfl]
  · intro T hT
    obtain ⟨D, hD⟩ := v.bounded
    have hD₀ := (norm_nonneg _).trans (hD (0, 0))
    refine ⟨(Real.exp (a * T) * D) ^ 2 + Mf ^ 2, ?_⟩
    intro t htx x
    rcases htx.1.eq_or_lt with he | hp
    · subst t
      have hu (ω : Ω) : u ω 0 x = f (cellIndex h x) := by simp [u, initialSlice, hv₀ ω 0 x le_rfl]
      simp only [hu, integral_const, measureReal_univ_eq_one, one_smul]
      exact ⟨integrable_const _, by
        have H := pow_le_pow_left₀ (abs_nonneg _) (hf (cellIndex h x)) 2
        rw [sq_abs] at H
        nlinarith only [H, sq_nonneg (Real.exp (a * T) * D)]⟩
    · have hU (ω : Ω) : u ω t x = Real.exp (a * t) * v.val ω t x := by
        simp [u, initialSlice, max_eq_left hp.le, hp.ne']
      have hn : (∫ ω, v.val ω t x ^ 2 ∂P) ≤ D ^ 2 := by
        have H := pow_le_pow_left₀ (norm_nonneg _) (hD (t, x)) 2
        rw [← dist_zero_right, dist_sq_L2_eq_integral] at H
        refine le_trans (le_of_eq ?_) H
        apply integral_congr_ae
        filter_upwards [v.atLp_ae (t, x), Lp.coeFn_zero ℝ 2 P] with ω hω hz
        change _ = (v.atLp (t, x) ω - (0 : Lp ℝ 2 P) ω) ^ 2
        rw [hω, hz, Pi.zero_apply, sub_zero]
      have hi := (v.squareIntegrable (t, x)).integrable_sq.const_mul (Real.exp (a * t) ^ 2)
      simp_rw [hU, mul_pow]
      refine ⟨hi, ?_⟩
      rw [integral_const_mul]
      calc
        _ ≤ Real.exp (a * t) ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_left hn (sq_nonneg _)
        _ ≤ (Real.exp (a * T) * D) ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htx.2 ha.le)) hD₀) 2
        _ ≤ _ := by
          rw [← mul_pow]
          exact le_add_of_nonneg_right (sq_nonneg Mf)
  · intro t ht x
    let τ : ℝ≥0 := ⟨t, ht.le⟩
    obtain ⟨g, hg, he⟩ := hv τ x ht
    let c := Real.exp (a * t)
    let G : PredictableL2 F := ⟨fun z => c * g.val z, g.predictable.const_mul _,
      g.squareIntegrable.const_mul _⟩
    refine ⟨G, ?_, ?_⟩
    · intro z
      change c * g.val z = _
      rw [hg]
      change c * (dampedRow h a t (cellIndex h x) z.2 * scaledCoeff a σ v.val z) = _
      by_cases hz : 0 < z.2.1 ∧ z.2.1 < t
      · have hex : c * (Real.exp (-a * (t - z.2.1)) * Real.exp (-(a * z.2.1))) = 1 := by
          dsimp [c]
          rw [← Real.exp_add, ← Real.exp_add, show a * t + (-a * (t - z.2.1) + -(a * z.2.1)) = 0 by ring,
            Real.exp_zero]
        simp only [scaledCoeff, dampedRow, if_pos hz, max_eq_left hz.1.le, neg_zero, zero_mul,
          Real.exp_zero, one_mul, u, initialSlice, if_neg hz.1.ne', add_zero]
        calc
          _ = (c * (Real.exp (-a * (t - z.2.1)) * Real.exp (-(a * z.2.1)))) *
              (spatialRow h (t - z.2.1) (cellIndex h x) z.2.2 *
                σ (Real.exp (a * z.2.1) * v.val z.1 z.2.1 z.2.2)) := by ring
          _ = _ := by rw [hex, one_mul]
      · simp [dampedRow, hz]
    · have hG := W.walshIntegral.linear c 0 g g G (Eventually.of_forall fun _ => by
        change _ = _ + 0 * _; rw [zero_mul, add_zero])
      rw [zero_smul, add_zero] at hG
      filter_upwards [he, Lp.coeFn_smul c (W.walshIntegral.integral g)] with ω hw hs
      rw [hG, hs, Pi.smul_apply, smul_eq_mul]
      simp only [u, max_eq_left ht.le, initialSlice, if_neg ht.ne', add_zero]
      change v.val ω t x = _ at hw
      rw [hw, mul_add]
      dsimp [c, τ]
      rw [← mul_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero, one_mul]

/-- The regularized square-root coefficient is covered on every positive mesh. -/
theorem exists_regularizedLatticeMild [IsProbabilityMeasure P] (W : WhiteNoise F)
    {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (f : ℤ → ℝ) (b : Field Ω)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    {Mf Mb : ℝ} (hf : ∀ j, |f j| ≤ Mf) (hMb : 0 ≤ Mb) (hM : ∀ ω t x, |b ω t x| ≤ Mb) :
    ∃ u : Field Ω, IsLatticeMild W h (regularizedCoeff η) f b u := by
  let L : ℝ≥0 := ⟨(2 * Real.sqrt η)⁻¹, by positivity⟩
  have hL : LipschitzWith L (regularizedCoeff η) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [L, Real.dist_eq, div_eq_mul_inv, mul_comm] using abs_regularizedCoeff_sub_le hη x y
  exact exists_latticeMild W hh hL (by simp [regularizedCoeff]) f b hb hf hMb hM

/-- The spatial integral defining the initial term is the lattice semigroup sum. -/
theorem initialFlow_eq_sum {h : ℝ} (hh : 0 < h) (f : ℤ → ℝ) {M : ℝ}
    (hf : ∀ j, |f j| ≤ M) (t : ℝ) (i : ℤ) :
    initialFlow h f t i = ∑' j, poissonRow h t (j - i) * f j := by
  let g := fun j => poissonRow h t (j - i) * f j
  have hs := (Equiv.subRight i).hasSum_iff.mpr (poissonRow_hasSum h t)
  change HasSum (fun j => poissonRow h t (j - i)) 1 at hs
  have hg : Summable (fun j => ‖g j‖) := (hs.summable.mul_right M).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun j => by
      dsimp [g]
      rw [abs_mul, abs_of_nonneg (poissonRow_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (hf _) (poissonRow_nonneg _ _ _))
  change (∫ y, spatialRow h t i y * f (cellIndex h y)) = _
  simpa only [g, spatialRow, div_mul_eq_mul_div] using (integral_cellArray hh g hg).2

end SBM.SelectionLatticeMild
