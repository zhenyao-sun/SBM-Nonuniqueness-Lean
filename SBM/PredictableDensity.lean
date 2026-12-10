import SBM.WalshOperator
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology symmDiff

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The predictable generators are closed under nonempty binary intersection. -/
theorem StochasticBasis.isPiSystem_predictableGenerators (F : StochasticBasis Ω P) :
    IsPiSystem F.predictableGenerators := by
  intro E hE G hG hne
  rcases hE with ⟨r, A, hA, rfl⟩ | ⟨A, B, hA, hB, rfl⟩ <;>
    rcases hG with ⟨q, C, hC, rfl⟩ | ⟨C, D, hC, hD, rfl⟩
  · obtain ⟨z, hz, hz'⟩ := hne
    have htime : max r.start q.start ≤ min r.stop q.stop :=
      (max_lt (mem_Ioc.mp hz.2.1).1 (mem_Ioc.mp hz'.2.1).1).le.trans
        (le_min (mem_Ioc.mp hz.2.1).2 (mem_Ioc.mp hz'.2.1).2)
    let rq : Rectangle :=
      { start := max r.start q.start
        stop := min r.stop q.stop
        nonneg_start := r.nonneg_start.trans (le_max_left _ _)
        start_le_stop := htime
        spatial := r.spatial ∩ q.spatial
        measurable_spatial := r.measurable_spatial.inter q.measurable_spatial
        finite_spatial := (measure_mono inter_subset_left).trans_lt r.finite_spatial }
    have hrq : r.region ∩ q.region = rq.region := by
      rw [Rectangle.region, Rectangle.region, prod_inter_prod, Ioc_inter_Ioc]
      rfl
    exact Or.inl ⟨rq, A ∩ C,
      (F.filtration.mono (le_max_left _ _) _ hA).inter
        (F.filtration.mono (le_max_right _ _) _ hC), by rw [prod_inter_prod, hrq]⟩
  · obtain ⟨z, hz, hz'⟩ := hne
    have hpos := (r.region_subset_positiveTime hz.2).1
    have hzero : z.2.1 = 0 := hz'.2.1
    exact False.elim ((ne_of_gt hpos) hzero)
  · obtain ⟨z, hz, hz'⟩ := hne
    have hpos := (q.region_subset_positiveTime hz'.2).1
    have hzero : z.2.1 = 0 := hz.2.1
    exact False.elim ((ne_of_gt hpos) hzero)
  · exact Or.inr ⟨A ∩ C, B ∩ D, hA.inter hC, hB.inter hD, by
      rw [prod_inter_prod, prod_inter_prod, inter_self]⟩

/-- Time-zero predictable generators have zero space-time intensity. -/
theorem noiseProductMeasure_timeZero (A : Set Ω) (B : Set ℝ)
    (hB : MeasurableSet B) :
    noiseProductMeasure P (A ×ˢ ({0} ×ˢ B)) = 0 := by
  rw [noiseProductMeasure, Measure.prod_prod, intensity,
    Measure.restrict_apply ((measurableSet_singleton 0).prod hB), prod_inter_prod]
  have hzero : ({0} ∩ Ioi 0 : Set ℝ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hx'⟩
    rw [mem_singleton_iff.mp hx] at hx'
    exact lt_irrefl (0 : ℝ) (mem_Ioi.mp hx')
  simp [hzero]

/-- Finite rectangular windows exhaust the positive-time noise domain. -/
noncomputable def noiseWindow (n : ℕ) : Rectangle where
  start := 0
  stop := n
  nonneg_start := le_rfl
  start_le_stop := Nat.cast_nonneg n
  spatial := Icc (- (n : ℝ)) n
  measurable_spatial := measurableSet_Icc
  finite_spatial := by simp [Real.volume_Icc]

theorem noiseWindow_mono : Monotone (fun n => (noiseWindow n).region) := by
  intro m n h p hp
  have h' : (m : ℝ) ≤ n := by exact_mod_cast h
  exact ⟨⟨hp.1.1, hp.1.2.trans h'⟩, ⟨(neg_le_neg h').trans hp.2.1, hp.2.2.trans h'⟩⟩

theorem iUnion_noiseWindow : ⋃ n, (noiseWindow n).region = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
  ext p
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    exact (noiseWindow n).region_subset_positiveTime hn
  · intro hp
    obtain ⟨n, hn⟩ := exists_nat_gt (max p.1 |p.2|)
    have ht : p.1 < (n : ℝ) := (le_max_left _ _).trans_lt hn
    have hx : |p.2| < (n : ℝ) := (le_max_right _ _).trans_lt hn
    exact mem_iUnion.mpr ⟨n, ⟨⟨hp.1, ht.le⟩, (abs_lt.mp hx).1.le, (abs_lt.mp hx).2.le⟩⟩

/-- The window exhaustion covers the support of the noise product measure. -/
theorem ae_mem_noiseWindow : ∀ᵐ p ∂noiseProductMeasure P,
    ∃ n, p.2 ∈ (noiseWindow n).region := by
  have hset : {p : Ω × SpaceTime | ¬∃ n, p.2 ∈ (noiseWindow n).region} =
      univ ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))ᶜ := by
    ext p
    simp only [mem_setOf_eq, mem_prod, mem_univ, true_and, mem_compl_iff,
      ← iUnion_noiseWindow, mem_iUnion]
  rw [ae_iff, hset, noiseProductMeasure, Measure.prod_prod, intensity]
  have hs : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  rw [Measure.restrict_apply hs.compl, compl_inter_self, measure_empty, mul_zero]

private theorem indicator_mem_of_monotone {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {D : Submodule ℝ (Lp ℝ 2 μ)} (hD : IsClosed (D : Set (Lp ℝ 2 μ)))
    {s : ℕ → Set α} (hs : ∀ n, MeasurableSet (s n)) (hmon : Monotone s)
    {E : Set α} (hE : MeasurableSet E) (hμE : μ E ≠ ∞) (hunion : ⋃ n, s n = E)
    (hmem : ∀ n (hf : μ (s n) ≠ ∞), indicatorConstLp 2 (hs n) hf (1 : ℝ) ∈ D) :
    indicatorConstLp 2 hE hμE (1 : ℝ) ∈ D := by
  have hsub n : s n ⊆ E := hunion ▸ subset_iUnion s n
  have hfin n : μ (s n) ≠ ∞ := ((measure_mono (hsub n)).trans_lt hμE.lt_top).ne
  have hmeasure : Tendsto (fun n => μ (s n)) atTop (𝓝 (μ E)) := by
    simpa only [Function.comp_apply, hunion] using tendsto_measure_iUnion_atTop (μ := μ) hmon
  have hdiff (n : ℕ) : μ (s n ∆ E) = μ E - μ (s n) := by
    rw [symmDiff_eq_sup_sdiff_inf, sup_eq_right.mpr (hsub n), inf_eq_left.mpr (hsub n)]
    exact measure_diff (hsub n) (hs n).nullMeasurableSet (hfin n)
  have hlim : Tendsto (fun n => μ (s n ∆ E)) atTop (𝓝 0) := by
    simp_rw [hdiff]
    exact (ENNReal.tendsto_const_sub_nhds_zero_iff hμE (fun n => measure_mono (hsub n))).2 hmeasure
  have hind := tendsto_indicatorConstLp_set (p := 2) (hs := hE) (hμs := hμE) (ht := hs)
    (hμt := hfin) (c := (1 : ℝ)) (by simp) hlim
  exact hD.mem_of_tendsto hind (Eventually.of_forall fun n => hmem n (hfin n))

private theorem indicator_congr {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (h : s = t) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hfs : μ s ≠ ∞) (hft : μ t ≠ ∞) :
    indicatorConstLp 2 hs hfs (1 : ℝ) = indicatorConstLp 2 ht hft (1 : ℝ) := by
  subst t
  rfl

private theorem indicator_zero_of_measure_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (hf : μ s ≠ ∞) (hzero : μ s = 0) :
    indicatorConstLp 2 hs hf (1 : ℝ) = 0 := by
  apply norm_eq_zero.mp
  rw [norm_indicatorConstLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]
  simp [measureReal_def, hzero]

private theorem WhiteNoise.indicator_mem_of_generator [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) {S : Set (Ω × SpaceTime)}
    (hS : S ∈ F.predictableGenerators) (hm : MeasurableSet S)
    (hμ : noiseProductMeasure P S ≠ ∞) :
    indicatorConstLp 2 hm hμ (1 : ℝ) ∈ W.walshOperator.domain := by
  rcases hS with ⟨r, A, hA, rfl⟩ | ⟨A, B, hA, hB, rfl⟩
  · obtain ⟨x, hx, _⟩ := W.walshOperator_elementary r A hA
    change x.val = indicatorConstLp 2 hm hμ (1 : ℝ) at hx
    exact hx ▸ x.property
  · rw [indicator_zero_of_measure_zero hm hμ (noiseProductMeasure_timeZero A B hB)]
    exact Submodule.zero_mem _

/-- A predictable event restricted to a finite noise window yields an
admissible indicator for the closed Walsh operator. -/
theorem WhiteNoise.indicator_window_mem_domain [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) (n : ℕ)
    {S : Set (Ω × SpaceTime)} (hS : MeasurableSet[F.predictable] S) :
    let K : Set (Ω × SpaceTime) := univ ×ˢ (noiseWindow n).region
    ∀ (hm : MeasurableSet (S ∩ K)) (hf : noiseProductMeasure P (S ∩ K) ≠ ∞),
      indicatorConstLp 2 hm hf (1 : ℝ) ∈ W.walshOperator.domain := by
  let K : Set (Ω × SpaceTime) := univ ×ˢ (noiseWindow n).region
  let μ := noiseProductMeasure P
  let D := W.walshOperator.domain
  have hKm : MeasurableSet K := MeasurableSet.univ.prod (noiseWindow n).measurableSet_region
  have hKfin : μ K < ∞ := by
    change noiseProductMeasure P (univ ×ˢ (noiseWindow n).region) < ∞
    rw [noiseProductMeasure, Measure.prod_prod, measure_univ, one_mul]
    exact (noiseWindow n).intensity_region_lt_top
  have hKgen : K ∈ F.predictableGenerators := Or.inl ⟨noiseWindow n, univ, MeasurableSet.univ, rfl⟩
  have hfin (T : Set (Ω × SpaceTime)) : μ (T ∩ K) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt hKfin).ne
  change ∀ hm hf, indicatorConstLp 2 hm hf (1 : ℝ) ∈ D
  refine @MeasurableSpace.induction_on_inter _ F.predictable
    (fun E _ => ∀ (hm : MeasurableSet (E ∩ K)) (hf : μ (E ∩ K) ≠ ∞),
      indicatorConstLp 2 hm hf (1 : ℝ) ∈ D)
    F.predictableGenerators rfl F.isPiSystem_predictableGenerators ?_ ?_ ?_ ?_ S hS
  · intro hm hf
    rw [indicator_zero_of_measure_zero hm hf (by simp)]
    exact D.zero_mem
  · intro E hE hm hf
    by_cases hne : (E ∩ K).Nonempty
    · exact W.indicator_mem_of_generator (F.isPiSystem_predictableGenerators E hE K hKgen hne)
        hm hf
    · rw [indicator_zero_of_measure_zero hm hf (by simp [Set.not_nonempty_iff_eq_empty.mp hne])]
      exact D.zero_mem
  · intro E hE ih hm hf
    have hEm := F.predictable_le _ hE
    have hdisj : Disjoint (Eᶜ ∩ K) (E ∩ K) := by
      exact (disjoint_compl_left : Disjoint Eᶜ E).mono inter_subset_left inter_subset_left
    have hUnion : Eᶜ ∩ K ∪ E ∩ K = K := by
      rw [← union_inter_distrib_right, compl_union_self, univ_inter]
    have hEq := indicatorConstLp_disjoint_union (p := 2) hm (hEm.inter hKm)
      hf (hfin E) hdisj (1 : ℝ)
    have hKmem := W.indicator_mem_of_generator hKgen hKm hKfin.ne
    have hsum : indicatorConstLp 2 hm hf (1 : ℝ) +
        indicatorConstLp 2 (hEm.inter hKm) (hfin E) (1 : ℝ) ∈ D := by
      rw [← hEq]
      rwa [indicator_congr hUnion]
    have hsub := D.sub_mem hsum (ih (hEm.inter hKm) (hfin E))
    simpa only [add_sub_cancel_right] using hsub
  · intro f hdisj hfm ih hm hf
    let U (k : ℕ) : Set (Ω × SpaceTime) := ⋃ i < k, f i ∩ K
    have hUm (k : ℕ) : MeasurableSet (U k) :=
      MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => (F.predictable_le _ (hfm i)).inter hKm))
    have hmon : Monotone U := by
      intro i j hij z hz
      simp only [U, mem_iUnion] at hz ⊢
      obtain ⟨k, hk, hz⟩ := hz
      exact ⟨k, hk.trans_le hij, hz⟩
    have hUun : ⋃ k, U k = (⋃ i, f i) ∩ K := by
      ext z
      simp only [U, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨k, i, hik, hi, hk⟩
        exact ⟨⟨i, hi⟩, hk⟩
      · rintro ⟨⟨i, hi⟩, hk⟩
        exact ⟨i + 1, i, Nat.lt_succ_self i, hi, hk⟩
    refine indicator_mem_of_monotone W.isClosed_walshOperator_domain hUm hmon hm hf hUun ?_
    intro k
    induction k with
    | zero =>
      intro hk
      rw [indicator_zero_of_measure_zero (hUm 0) hk (by simp [U])]
      exact D.zero_mem
    | succ k ihk =>
      intro hk
      have hUsub : U k ⊆ (⋃ i, f i) ∩ K := by rw [← hUun]; exact subset_iUnion U k
      have hkfin : μ (U k) ≠ ∞ := ((measure_mono hUsub).trans_lt hf.lt_top).ne
      have hsplit : U (k + 1) = U k ∪ (f k ∩ K) := by
        ext z
        simp only [U, mem_iUnion, mem_union]
        constructor
        · rintro ⟨i, hi, hz⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · exact Or.inl ⟨i, h, hz⟩
          · exact Or.inr hz
        · rintro (⟨i, hi, hz⟩ | hz)
          · exact ⟨i, hi.trans (Nat.lt_succ_self k), hz⟩
          · exact ⟨k, Nat.lt_succ_self k, hz⟩
      have hdisjU : Disjoint (U k) (f k ∩ K) := by
        rw [Set.disjoint_left]
        intro z hz hz'
        obtain ⟨i, hi, hzi⟩ := by simpa only [U, mem_iUnion] using hz
        exact (Set.disjoint_left.mp (hdisj hi.ne)) hzi.1 hz'.1
      have hfm' := (F.predictable_le _ (hfm k)).inter hKm
      have hsum := D.add_mem (ihk hkfin) (ih k hfm' (hfin (f k)))
      rw [← indicatorConstLp_disjoint_union (hUm k) hfm' hkfin (hfin (f k))
        hdisjU (1 : ℝ)] at hsum
      rwa [indicator_congr hsplit]

/-- Every predictable event of finite product measure has an indicator in the
closed Walsh operator's domain. -/
theorem WhiteNoise.predictable_indicator_mem_domain [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F)
    {S : Set (Ω × SpaceTime)} (hS : MeasurableSet[F.predictable] S)
    (hf : noiseProductMeasure P S ≠ ∞) :
    indicatorConstLp 2 (F.predictable_le _ hS) hf (1 : ℝ) ∈ W.walshOperator.domain := by
  let μ := noiseProductMeasure P
  let T (n : ℕ) : Set (Ω × SpaceTime) := S ∩ (univ ×ˢ (noiseWindow n).region)
  let E := ⋃ n, T n
  have hTm (n : ℕ) : MeasurableSet (T n) :=
    (F.predictable_le _ hS).inter (MeasurableSet.univ.prod (noiseWindow n).measurableSet_region)
  have hTmon : Monotone T :=
    fun _ _ h => inter_subset_inter_right _ (prod_mono subset_rfl (noiseWindow_mono h))
  have hEm : MeasurableSet E := MeasurableSet.iUnion hTm
  have hES : E ⊆ S := iUnion_subset fun _ => inter_subset_left
  have hEf : μ E ≠ ∞ := ((measure_mono hES).trans_lt hf.lt_top).ne
  have hE :=
    indicator_mem_of_monotone W.isClosed_walshOperator_domain hTm hTmon hEm hEf rfl
      (fun n hm => W.indicator_window_mem_domain n hS (hTm n) hm)
  have hSame : indicatorConstLp 2 hEm hEf (1 : ℝ) =
      indicatorConstLp 2 (F.predictable_le _ hS) hf (1 : ℝ) := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (hs := hEm) (hμs := hEf) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (hs := F.predictable_le _ hS) (hμs := hf) (c := (1 : ℝ)),
      ae_mem_noiseWindow (P := P)] with z hzE hzS hz
    rw [hzE, hzS]
    have hmem : z ∈ E ↔ z ∈ S := by
      refine ⟨fun h => hES h, fun h => ?_⟩
      obtain ⟨n, hn⟩ := hz
      exact mem_iUnion.mpr ⟨n, h, mem_univ _, hn⟩
    by_cases hzS' : z ∈ S
    · simp [Set.indicator_of_mem, hzS', hmem.mpr hzS']
    · have hzE' : z ∉ E := fun h => hzS' (hmem.mp h)
      simp [Set.indicator_of_notMem, hzS', hzE']
  rwa [hSame] at hE

/-- Every square-integrable predictable integrand is in the operator's domain. -/
theorem WhiteNoise.predictable_mem_domain [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) (g : PredictableL2 F) :
    g.squareIntegrable.toLp g.val ∈ W.walshOperator.domain := by
  let D := W.walshOperator.domain
  have hmeas : AEStronglyMeasurable[F.predictable] (g.squareIntegrable.toLp g.val)
      (noiseProductMeasure P) :=
    g.predictable.stronglyMeasurable.aestronglyMeasurable.congr g.squareIntegrable.coeFn_toLp.symm
  apply Lp.induction_stronglyMeasurable F.predictable_le (by simp)
    (fun x => x ∈ D) ?_ ?_ ?_ _ hmeas
  · intro c S hS hf
    have h1 := W.predictable_indicator_mem_domain hS hf.ne
    have hsmul : (Lp.simpleFunc.indicatorConst 2 (F.predictable_le _ hS) hf.ne c :
        Lp ℝ 2 (noiseProductMeasure P)) =
          c • indicatorConstLp 2 (F.predictable_le _ hS) hf.ne (1 : ℝ) := by
      change indicatorConstLp 2 (F.predictable_le _ hS) hf.ne c = _
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (hs := F.predictable_le _ hS) (hμs := hf.ne) (c := c),
        indicatorConstLp_coeFn (hs := F.predictable_le _ hS) (hμs := hf.ne) (c := (1 : ℝ)),
        Lp.coeFn_smul c (indicatorConstLp 2 (F.predictable_le _ hS) hf.ne (1 : ℝ))] with z hz hz1 hz2
      rw [hz, hz2]
      change _ = c * (indicatorConstLp 2 (F.predictable_le _ hS) hf.ne (1 : ℝ)) z
      rw [hz1]
      by_cases h : z ∈ S <;> simp [Set.indicator, h]
    rw [hsmul]
    exact D.smul_mem c h1
  · intro f h hf hh _ _ _ hfd hhd
    exact D.add_mem hfd hhd
  · exact W.isClosed_walshOperator_domain.preimage continuous_subtype_val

private noncomputable def WhiteNoise.walshArgument [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) (g : PredictableL2 F) :
    W.walshOperator.domain :=
  ⟨g.squareIntegrable.toLp g.val, W.predictable_mem_domain g⟩

/-- Construct the Walsh stochastic integral of predictable (L^2) integrands
from a given Gaussian space-time white noise. -/
noncomputable def WhiteNoise.walshIntegral [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) : WalshIntegral W where
  integral g := W.walshOperator (W.walshArgument g)
  linear a b g h k heq := by
    have harg : W.walshArgument k = a • W.walshArgument g + b • W.walshArgument h := by
      apply Subtype.ext
      change k.squareIntegrable.toLp k.val =
        a • g.squareIntegrable.toLp g.val + b • h.squareIntegrable.toLp h.val
      rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
      apply MemLp.toLp_congr
      exact heq
    change W.walshOperator.toFun (W.walshArgument k) =
      a • W.walshOperator.toFun (W.walshArgument g) + b • W.walshOperator.toFun (W.walshArgument h)
    rw [harg, map_add, map_smul, map_smul]
  isometry g := W.norm_walshOperator (W.walshArgument g)
  elementary r A g hA hval := by
    obtain ⟨x, hx, hvalue⟩ := W.walshOperator_elementary r A hA
    have harg : W.walshArgument g = x := by
      apply Subtype.ext
      change g.squareIntegrable.toLp g.val = x.val
      rw [hx]
      exact MemLp.toLp_congr _ _ hval
    rw [harg]
    exact hvalue

theorem WhiteNoise.walshIntegral_graph_mem [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) (g : PredictableL2 F) :
    (g.squareIntegrable.toLp g.val, W.walshIntegral.integral g) ∈ W.walshOperator.graph :=
  W.walshOperator.mem_graph (W.walshArgument g)

theorem WhiteNoise.eq_walshIntegral_of_graph_mem [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) (g : PredictableL2 F) (y : Lp ℝ 2 P)
    (hy : (g.squareIntegrable.toLp g.val, y) ∈ W.walshOperator.graph) :
    y = W.walshIntegral.integral g := by
  obtain ⟨x, hx₁, hx₂⟩ := (LinearPMap.mem_graph_iff _).mp hy
  exact hx₂.symm.trans (congrArg (fun x => W.walshOperator x) (Subtype.ext hx₁))

theorem WhiteNoise.inner_walshIntegral [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) (g h : PredictableL2 F) :
    ⟪W.walshIntegral.integral g, W.walshIntegral.integral h⟫_ℝ =
      ⟪g.squareIntegrable.toLp g.val, h.squareIntegrable.toLp h.val⟫_ℝ := by
  let I : W.walshOperator.domain →ₗᵢ[ℝ] Lp ℝ 2 P :=
    { W.walshOperator.toFun with norm_map' := W.norm_walshOperator }
  exact I.inner_map_map (W.walshArgument g) (W.walshArgument h)

end SBM
