import SBM.TiltedMartingale
import Mathlib.Topology.Algebra.Order.Archimedean

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- The terminal size bias bounds a deterministic-time downcrossing by
its own threshold, after testing against any event in the earlier past. -/
theorem likelihoodMeasure_downcrossing_le
    {ι : Type} [Preorder ι] (F : Filtration ι mΩ) {D : ι → Ω → ℝ}
    (hD : Martingale D F P) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T)
    (h₀ : ∀ r ω, 0 ≤ D r ω)
    {c : ℝ} (hc : 0 ≤ c) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    let Q := likelihoodMeasure P (D T)
    let E := {ω | D t ω < c * D s ω}
    Q.real (A ∩ E) ≤ c * Q.real A := by
  let Q := likelihoodMeasure P (D T)
  let E := {ω | D t ω < c * D s ω}
  have hL : Measurable[mΩ] (D T) := (hD.1 T).measurable.mono (F.le T) le_rfl
  have hDt : D t =ᵐ[P] P[D T | F t] := (hD.condExp_ae_eq htT).symm
  have hDs : D s =ᵐ[P] P[D T | F s] := (hD.condExp_ae_eq (hst.trans htT)).symm
  have hE : MeasurableSet[F t] E := measurableSet_lt (hD.1 t).measurable
    (((hD.1 s).mono (F.mono hst)).measurable.const_mul c)
  have hAE : MeasurableSet[F t] (A ∩ E) := (F.mono hst _ hA).inter hE
  have hSet (r : ι) {B : Set Ω} (hB : MeasurableSet[F r] B)
      (hr : D r =ᵐ[P] P[D T | F r]) :
      Q.real B = ∫ ω in B, D r ω ∂P := by
    have he := setIntegral_likelihoodMeasure F r hL (hD.integrable T) (h₀ T)
      (Z := fun _ => (1 : ℝ)) stronglyMeasurable_const
      (by simpa only [Pi.mul_def, mul_one] using hD.integrable T) hr hB
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using he
  have hmono : (∫ ω in A ∩ E, D t ω ∂P) ≤ ∫ ω in A ∩ E, c * D s ω ∂P := by
    refine integral_mono_ae (hD.integrable t).integrableOn
      ((hD.integrable s).const_mul c).integrableOn ?_
    exact (ae_restrict_mem (F.le t _ hAE)).mono fun ω hω => (hω.2 : D t ω < c * D s ω).le
  have hrestrict : (∫ ω in A ∩ E, c * D s ω ∂P) ≤ ∫ ω in A, c * D s ω ∂P :=
    setIntegral_mono_set ((hD.integrable s).const_mul c).integrableOn
      (ae_of_all _ fun ω => mul_nonneg hc (h₀ s ω)) inter_subset_left.eventuallyLE
  change Q.real (A ∩ E) ≤ c * Q.real A
  rw [hSet t hAE hDt, hSet s hA hDs]
  exact hmono.trans (hrestrict.trans_eq (integral_const_mul _ _))

/-- The earlier conditional probability of a deterministic-time downcrossing
is bounded by the relative threshold under terminal size bias. -/
theorem condExp_likelihoodMeasure_downcrossing_le
    {ι : Type} [Preorder ι] (F : Filtration ι mΩ) {D : ι → Ω → ℝ}
    (hD : Martingale D F P) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T)
    (h₀ : ∀ r ω, 0 ≤ D r ω) (hT : (∫ ω, D T ω ∂P) = 1)
    {c : ℝ} (hc : 0 ≤ c) :
    let Q := likelihoodMeasure P (D T)
    let E := {ω | D t ω < c * D s ω}
    Q[E.indicator (fun _ => (1 : ℝ)) | F s] ≤ᵐ[Q] fun _ => c := by
  let Q := likelihoodMeasure P (D T)
  let E := {ω | D t ω < c * D s ω}
  let f := E.indicator (fun _ => (1 : ℝ))
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability
    (hD.integrable T) (ae_of_all _ (h₀ T)) hT
  have hE : MeasurableSet[mΩ] E := F.le t _
    (measurableSet_lt (hD.1 t).measurable
      (((hD.1 s).mono (F.mono hst)).measurable.const_mul c))
  have hf : Integrable f Q := (integrable_const _).indicator hE
  have hg : StronglyMeasurable[F s] (Q[f | F s]) := stronglyMeasurable_condExp
  have hc' : StronglyMeasurable[F s] (fun _ : Ω => c) := stronglyMeasurable_const
  change Q[f | F s] ≤ᵐ[Q] fun _ => c
  apply ae_le_of_ae_le_trim (hm := F.le s)
  refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim (F.le s) hg)
    ((integrable_const c).trim (F.le s) hc') ?_
  intro A hA _
  rw [← setIntegral_trim (F.le s) hg hA, ← setIntegral_trim (F.le s) hc' hA,
    setIntegral_condExp (F.le s) hf hA, setIntegral_const, smul_eq_mul]
  have hTest := likelihoodMeasure_downcrossing_le F hD hst htT h₀ hc hA
  change Q.real (A ∩ E) ≤ c * Q.real A at hTest
  simpa only [f, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Measure.restrict_apply hE, inter_comm, mul_comm, one_mul] using hTest

/-- Searching a finite ordered set of times for the first downcrossing
costs only the relative threshold under the terminal size bias. -/
theorem likelihoodMeasure_finite_downcrossing_le
    {ι : Type} [LinearOrder ι] (F : Filtration ι mΩ) {D : ι → Ω → ℝ}
    (hD : Martingale D F P) {s T : ι} (h₀ : ∀ r ω, 0 ≤ D r ω)
    (S : Finset ι) (hS : ∀ t ∈ S, s ≤ t ∧ t ≤ T)
    {c : ℝ} (hc : 0 ≤ c) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    let Q := likelihoodMeasure P (D T)
    let E := {ω | ∃ t ∈ S, D t ω < c * D s ω}
    Q.real (A ∩ E) ≤ c * Q.real A := by
  classical
  let Q := likelihoodMeasure P (D T)
  let R := likelihoodMeasure P (D s)
  let E (t : ι) := {ω | D t ω < c * D s ω}
  let B (t : ι) := (A ∩ E t) \ (⋃ r ∈ S.filter (· < t), E r)
  have hE {t : ι} (ht : s ≤ t) : MeasurableSet[F t] (E t) :=
    measurableSet_lt (hD.1 t).measurable (((hD.1 s).mono (F.mono ht)).measurable.const_mul c)
  have hB (t : ι) (ht : t ∈ S) : MeasurableSet[F t] (B t) := by
    refine ((F.mono (hS t ht).1 _ hA).inter (hE (hS t ht).1)).diff ?_
    refine (S.filter (· < t)).measurableSet_biUnion ?_
    intro r hr
    obtain ⟨hrs, hrt⟩ := Finset.mem_filter.mp hr
    exact F.mono hrt.le _ (hE (hS r hrs).1)
  have hDis : (↑S : Set ι).PairwiseDisjoint B := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hwi hwj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hwj.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩, hwi.1.2⟩)
    · exact hwi.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h⟩, hwj.1.2⟩)
  have hUnion : (⋃ t ∈ S, B t) = A ∩ {ω | ∃ t ∈ S, ω ∈ E t} := by
    ext ω
    constructor
    · intro hw
      obtain ⟨t, ht, hwt⟩ := mem_iUnion₂.mp hw
      exact ⟨hwt.1.1, t, ht, hwt.1.2⟩
    · rintro ⟨hwA, t, ht, hwt⟩
      let U := S.filter (fun r => ω ∈ E r)
      have hU : U.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hwt⟩⟩
      obtain ⟨hminS, hminE⟩ := Finset.mem_filter.mp (U.min'_mem hU)
      refine mem_iUnion₂.mpr ⟨U.min' hU, hminS, ⟨⟨hwA, hminE⟩, ?_⟩⟩
      intro hw
      obtain ⟨r, hr, hwr⟩ := mem_iUnion₂.mp hw
      obtain ⟨hrS, hlt⟩ := Finset.mem_filter.mp hr
      exact hlt.not_ge (U.min'_le _ (Finset.mem_filter.mpr ⟨hrS, hwr⟩))
  have hL (r : ι) : Measurable[mΩ] (D r) := (hD.1 r).measurable.mono (F.le r) le_rfl
  have hMass (r u : ι) (hru : r ≤ u) (C : Set Ω) (hC : MeasurableSet[F r] C) :
      (likelihoodMeasure P (D u)).real C = ∫ ω in C, D r ω ∂P := by
    have he := setIntegral_likelihoodMeasure F r (hL u) (hD.integrable u) (h₀ u)
      (Z := fun _ => (1 : ℝ)) stronglyMeasurable_const
      (by simpa only [Pi.mul_def, mul_one] using hD.integrable u)
      (hD.condExp_ae_eq hru).symm hC
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using he
  have hMass' (C : Set Ω) (hC : MeasurableSet[mΩ] C) :
      R.real C = ∫ ω in C, D s ω ∂P := by
    change (likelihoodMeasure P (D s)).real C = _
    rw [Measure.real, likelihoodMeasure, withDensity_apply _ hC,
      ← ofReal_integral_eq_lintegral_ofReal (hD.integrable s).integrableOn
        (ae_of_all _ (h₀ s)), ENNReal.toReal_ofReal (integral_nonneg (h₀ s))]
  have hFinite (r : ι) : IsFiniteMeasure (likelihoodMeasure P (D r)) :=
    isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal (hD.integrable r) (ae_of_all _ (h₀ r))]
      exact ENNReal.ofReal_ne_top)
  letI : IsFiniteMeasure Q := hFinite T
  letI : IsFiniteMeasure R := hFinite s
  have hBm (t : ι) (ht : t ∈ S) : MeasurableSet[mΩ] (B t) := F.le t _ (hB t ht)
  have hStep (t : ι) (ht : t ∈ S) : Q.real (B t) ≤ c * R.real (B t) := by
    rw [hMass t T (hS t ht).2 (B t) (hB t ht), hMass' _ (hBm t ht),
      ← integral_const_mul]
    exact integral_mono_ae (hD.integrable t).integrableOn
      ((hD.integrable s).const_mul c).integrableOn
      ((ae_restrict_mem (hBm t ht)).mono fun ω hw => (hw.1.2 : D t ω < c * D s ω).le)
  by_cases hSN : S.Nonempty
  · obtain ⟨t, ht⟩ := hSN
    have hsT : s ≤ T := (hS t ht).1.trans (hS t ht).2
    have hQA : Q.real A = R.real A := (hMass s T hsT A hA).trans
      (hMass' A (F.le s _ hA)).symm
    have hUnionSub : (⋃ t ∈ S, B t) ⊆ A := hUnion ▸ inter_subset_left
    change Q.real (A ∩ {ω | ∃ t ∈ S, ω ∈ E t}) ≤ c * Q.real A
    rw [← hUnion, hQA,
      measureReal_biUnion_finset hDis hBm (fun _ _ => measure_ne_top _ _)]
    calc
      (∑ t ∈ S, Q.real (B t)) ≤ ∑ t ∈ S, c * R.real (B t) :=
        Finset.sum_le_sum hStep
      _ = c * R.real (⋃ t ∈ S, B t) := by
        rw [measureReal_biUnion_finset hDis hBm (fun _ _ => measure_ne_top _ _),
          Finset.mul_sum]
      _ ≤ c * R.real A := mul_le_mul_of_nonneg_left (measureReal_mono hUnionSub) hc
  · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSN
    change Q.real (A ∩ {ω | ∃ t ∈ S, ω ∈ E t}) ≤ c * Q.real A
    simpa [hEmpty] using mul_nonneg hc (measureReal_nonneg (μ := Q) (s := A))

/-- The finite first-crossing argument extends to continuous paths by a
dense grid on the closed observation interval, including both endpoints. -/
theorem likelihoodMeasure_interval_downcrossing_le
    (F : Filtration ℝ mΩ) {D : ℝ → Ω → ℝ} (hD : Martingale D F P)
    {s b T : ℝ} (hsb : s ≤ b) (hbT : b ≤ T)
    (h₀ : ∀ r ω, 0 ≤ D r ω) (hcont : ∀ ω, ContinuousOn (D · ω) (Icc s b))
    {c : ℝ} (hc : 0 ≤ c) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    let Q := likelihoodMeasure P (D T)
    let E := {ω | ∃ t ∈ Icc s b, D t ω < c * D s ω}
    Q.real (A ∩ E) ≤ c * Q.real A := by
  classical
  let Q := likelihoodMeasure P (D T)
  let E := {ω | ∃ t ∈ Icc s b, D t ω < c * D s ω}
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let clamp (r : ℝ) := max s (min b r)
  have hCl (r : ℝ) : clamp r ∈ Icc s b := ⟨le_max_left _ _, max_le hsb (min_le_left _ _)⟩
  let grid (k : ℕ) := clamp (q k : ℝ)
  let S (n : ℕ) := (Finset.range n).image grid
  let U (n : ℕ) := A ∩ {ω | ∃ t ∈ S n, D t ω < c * D s ω}
  have hS (n : ℕ) {t : ℝ} (ht : t ∈ S n) : t ∈ Icc s b := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    exact hCl _
  have hU : Monotone U := by
    intro n m hnm ω hω
    obtain ⟨ha, t, ht, hlt⟩ := hω
    exact ⟨ha, t, (Finset.image_subset_image (Finset.range_mono hnm)) ht, hlt⟩
  have heq : (⋃ n, U n) = A ∩ E := by
    ext ω
    constructor
    · intro hω
      obtain ⟨n, hAn, t, ht, hlt⟩ := mem_iUnion.mp hω
      exact ⟨hAn, t, hS n ht, hlt⟩
    · rintro ⟨hAw, t, ht, hlt⟩
      let openRegion := {r : ℝ | D (clamp r) ω < c * D s ω}
      have hClC : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
      have hDCl : Continuous fun r => D (clamp r) ω := by
        rw [← continuousOn_univ]
        exact (hcont ω).comp hClC.continuousOn (fun r _ => hCl r)
      have hOpen : IsOpen openRegion := isOpen_lt hDCl continuous_const
      have hMem : t ∈ openRegion := by
        change D (max s (min b t)) ω < c * D s ω
        simpa only [min_eq_right ht.2, max_eq_right ht.1] using hlt
      obtain ⟨_, hr, ⟨r, rfl⟩⟩ :=
        (Rat.denseRange_cast : DenseRange (fun r : ℚ => (r : ℝ))).inter_open_nonempty
          openRegion hOpen ⟨t, hMem⟩
      obtain ⟨k, rfl⟩ := hq r
      exact mem_iUnion.mpr ⟨k + 1, hAw, grid k,
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩, hr⟩
  letI : IsFiniteMeasure Q := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal (hD.integrable T) (ae_of_all _ (h₀ T))]
    exact ENNReal.ofReal_ne_top)
  have hBound (n : ℕ) : Q.real (U n) ≤ c * Q.real A :=
    likelihoodMeasure_finite_downcrossing_le F hD h₀ (S n)
      (fun t ht => ⟨(hS n ht).1, (hS n ht).2.trans hbT⟩) hc hA
  have hNonneg : 0 ≤ c * Q.real A := mul_nonneg hc measureReal_nonneg
  have hQ : Q (A ∩ E) ≤ ENNReal.ofReal (c * Q.real A) := by
    rw [← heq, hU.measure_iUnion]
    refine iSup_le fun n => ?_
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top Q (U n))]
      using ENNReal.ofReal_le_ofReal (hBound n)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ).trans_eq
    (ENNReal.toReal_ofReal hNonneg)

/-- Under terminal size bias, a continuous nonnegative density stays
strictly positive on the entire closed interval up to the horizon. -/
theorem likelihoodMeasure_interval_positive_ae
    (F : Filtration ℝ mΩ) {D : ℝ → Ω → ℝ} (hD : Martingale D F P)
    {s T : ℝ} (hsT : s ≤ T) (h₀ : ∀ r ω, 0 ≤ D r ω)
    (hme : (∫ ω, D T ω ∂P) = 1)
    (hcont : ∀ ω, ContinuousOn (D · ω) (Icc s T)) :
    let Q := likelihoodMeasure P (D T)
    ∀ᵐ ω ∂Q, ∀ t ∈ Icc s T, 0 < D t ω := by
  let Q := likelihoodMeasure P (D T)
  let B := {ω | D s ω = 0}
  let Bad := {ω | ¬ ∀ t ∈ Icc s T, 0 < D t ω}
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability
    (hD.integrable T) (ae_of_all _ (h₀ T)) hme
  have hB : MeasurableSet[F s] B := measurableSet_eq_fun (hD.1 s).measurable measurable_const
  have hBT := setIntegral_likelihoodMeasure F s
    ((hD.1 T).measurable.mono (F.le T) le_rfl) (hD.integrable T) (h₀ T)
    (Z := fun _ => (1 : ℝ)) stronglyMeasurable_const
    (by simpa only [Pi.mul_def, mul_one] using hD.integrable T)
    (hD.condExp_ae_eq hsT).symm hB
  have hBnull : Q B = 0 := by
    have hz : (∫ ω in B, D s ω ∂P) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero (fun ω h => h)
    have hReal : Q.real B = 0 := by
      simpa only [setIntegral_const, smul_eq_mul, mul_one, hz] using hBT
    exact ((ENNReal.toReal_eq_zero_iff (Q B)).mp hReal).resolve_right (measure_ne_top _ _)
  have hBound (c : ℝ) (hc : 0 < c) : Q.real Bad ≤ c := by
    let E := {ω | ∃ t ∈ Icc s T, D t ω < c * D s ω}
    have hEt := likelihoodMeasure_interval_downcrossing_le F hD hsT le_rfl h₀ hcont
      hc.le (A := univ) MeasurableSet.univ
    have hE : Q.real E ≤ c := by
      change Q.real (univ ∩ E) ≤ c * Q.real univ at hEt
      simpa only [univ_inter, measureReal_univ_eq_one, mul_one] using hEt
    have hCover : Bad ⊆ B ∪ E := by
      intro ω hω
      by_cases hZero : D s ω = 0
      · exact Or.inl hZero
      · change ¬ ∀ t ∈ Icc s T, 0 < D t ω at hω
        push_neg at hω
        obtain ⟨t, ht, hzt⟩ := hω
        have hZt : D t ω = 0 := le_antisymm hzt (h₀ t ω)
        have hPos := (h₀ s ω).lt_of_ne (Ne.symm hZero)
        refine Or.inr ⟨t, ht, ?_⟩
        rw [hZt]
        exact mul_pos hc hPos
    refine (measureReal_mono (μ := Q) hCover).trans
      ((measureReal_union_le (μ := Q) B E).trans ?_)
    simpa only [Measure.real, hBnull, ENNReal.toReal_zero, zero_add] using hE
  have hNull : Q Bad = 0 := by
    have hz : Q.real Bad = 0 := le_antisymm
      (le_of_not_gt fun h => (not_le_of_gt (half_lt_self h)) (hBound _ (half_pos h)))
      measureReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff (Q Bad)).mp hz).resolve_right (measure_ne_top _ _)
  exact ae_iff.mpr hNull

/-- The entire-interval positivity statement is invariant under replacing
the density by an adapted continuous modification on the interval. -/
theorem likelihoodMeasure_continuous_version_positive_ae
    (F : Filtration ℝ mΩ) {D : ℝ → Ω → ℝ} (hD : Martingale D F P)
    {s T : ℝ} (hsT : s ≤ T) (h₀ : ∀ r ω, 0 ≤ D r ω)
    (hme : (∫ ω, D T ω ∂P) = 1)
    {V : ℝ → Ω → ℝ} (hV₀ : ∀ t ∈ Icc s T, ∀ ω, 0 ≤ V t ω)
    (hVm : ∀ t ∈ Icc s T, StronglyMeasurable[F t] (V t))
    (hVe : ∀ t ∈ Icc s T, V t =ᵐ[P] D t)
    (hcont : ∀ ω, ContinuousOn (V · ω) (Icc s T)) :
    let Q := likelihoodMeasure P (D T)
    ∀ᵐ ω ∂Q, ∀ t ∈ Icc s T, 0 < V t ω := by
  let D' (t : ℝ) := if t ∈ Icc s T then V t else D t
  have he (t : ℝ) : D' t =ᵐ[P] D t := by
    by_cases ht : t ∈ Icc s T
    · simpa only [D', if_pos ht] using hVe t ht
    · simp only [D', if_neg ht, EventuallyEq.rfl]
  have hD'₀ (t : ℝ) (ω : Ω) : 0 ≤ D' t ω := by
    by_cases ht : t ∈ Icc s T
    · simpa only [D', if_pos ht] using hV₀ t ht ω
    · simpa only [D', if_neg ht] using h₀ t ω
  have hD' : Martingale D' F P := by
    refine ⟨?_, fun r t hrt => (condExp_congr_ae (he t)).trans
      ((hD.condExp_ae_eq hrt).trans (he r).symm)⟩
    intro t
    by_cases ht : t ∈ Icc s T
    · simpa only [D', if_pos ht] using hVm t ht
    · simpa only [D', if_neg ht] using hD.1 t
  have hme' := (integral_congr_ae (he T)).trans hme
  have hcont' (ω : Ω) : ContinuousOn (D' · ω) (Icc s T) :=
    (hcont ω).congr fun t ht => by simp only [D', if_pos ht]
  have hQ : likelihoodMeasure P (D' T) = likelihoodMeasure P (D T) :=
    withDensity_congr_ae ((he T).mono fun _ h => congrArg ENNReal.ofReal h)
  have hp := likelihoodMeasure_interval_positive_ae F hD' hsT hD'₀ hme' hcont'
  change ∀ᵐ ω ∂likelihoodMeasure P (D' T), ∀ t ∈ Icc s T, 0 < D' t ω at hp
  rw [hQ] at hp
  exact hp.mono fun ω hω t ht => by simpa only [D', if_pos ht] using hω t ht

/-- Conditional transport of a normalized pairing under terminal size
bias. Both numerators vanish wherever the corresponding mass vanishes. -/
theorem condExp_likelihoodMeasure_ratio
    {ι : Type} [Preorder ι] (F : Filtration ι mΩ) {D : ι → Ω → ℝ}
    (hD : Martingale D F P) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T)
    (h₀ : ∀ r ω, 0 ≤ D r ω) (hT : (∫ ω, D T ω ∂P) = 1)
    {X Y : Ω → ℝ} (hX : StronglyMeasurable[F t] X) (hY : StronglyMeasurable[F s] Y)
    {B : ℝ} (hB : 0 ≤ B) (hXb : ∀ ω, |X ω| ≤ B * D t ω)
    (hYb : ∀ ω, |Y ω| ≤ B * D s ω) (hXY : P[X | F s] =ᵐ[P] Y) :
    let Q := likelihoodMeasure P (D T)
    Q[(fun ω => X ω / D t ω) | F s] =ᵐ[Q] fun ω => Y ω / D s ω := by
  let Q := likelihoodMeasure P (D T)
  let U (ω : Ω) := X ω / D t ω
  let V (ω : Ω) := Y ω / D s ω
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability
    (hD.integrable T) (ae_of_all _ (h₀ T)) hT
  have hL : Measurable[mΩ] (D T) := (hD.1 T).measurable.mono (F.le T) le_rfl
  have hUm : StronglyMeasurable[F t] U := (hX.measurable.div (hD.1 t).measurable).stronglyMeasurable
  have hVm : StronglyMeasurable[F s] V := (hY.measurable.div (hD.1 s).measurable).stronglyMeasurable
  have hBound {w : Ω → ℝ} {r : ι} (hw : ∀ ω, |w ω| ≤ B * D r ω) (ω : Ω) :
      |w ω / D r ω| ≤ B := by
    by_cases h : D r ω = 0
    · simpa only [h, div_zero, abs_zero] using hB
    · rw [abs_div, abs_of_nonneg (h₀ r ω)]
      exact (div_le_iff₀ ((h₀ r ω).lt_of_ne (Ne.symm h))).mpr (hw ω)
  have hUi : Integrable U Q := (integrable_const B).mono'
    ((hUm.mono (F.le t)).aestronglyMeasurable) (ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs] using hBound hXb ω)
  have hVi : Integrable V Q := (integrable_const B).mono'
    ((hVm.mono (F.le s)).aestronglyMeasurable) (ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs] using hBound hYb ω)
  have hWeighted {w : Ω → ℝ} {r : ι} (hw : StronglyMeasurable[F r] w)
      (hb : ∀ ω, |w ω| ≤ B) : Integrable (D T * w) P := by
    refine ((hD.integrable T).abs.mul_const B).mono'
      (((hD.1 T).mono (F.le T)).mul (hw.mono (F.le r))).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg _)
  have hXi : Integrable X P := ((hD.integrable t).const_mul B).mono'
    ((hX.mono (F.le t)).aestronglyMeasurable) (ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs] using hXb ω)
  have hRecover {w : Ω → ℝ} {r : ι} (hw : ∀ ω, |w ω| ≤ B * D r ω) (ω : Ω) :
      D r ω * (w ω / D r ω) = w ω := by
    by_cases h : D r ω = 0
    · have hz : |w ω| ≤ 0 := by simpa only [h, mul_zero] using hw ω
      rw [h, zero_mul, abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))]
    · exact mul_div_cancel₀ _ h
  change Q[U | F s] =ᵐ[Q] V
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hUi
    (fun _ _ _ => hVi.integrableOn) ?_ hVm.aestronglyMeasurable
  intro A hA _
  have hV := setIntegral_likelihoodMeasure F s hL (hD.integrable T) (h₀ T) hVm
    (hWeighted hVm (hBound hYb)) (hD.condExp_ae_eq (hst.trans htT)).symm hA
  have hU := setIntegral_likelihoodMeasure F t hL (hD.integrable T) (h₀ T) hUm
    (hWeighted hUm (hBound hXb)) (hD.condExp_ae_eq htT).symm (F.mono hst A hA)
  change (∫ ω in A, V ω ∂Q) = ∫ ω in A, U ω ∂Q
  rw [hV, hU]
  simp only [U, V, hRecover hXb, hRecover hYb]
  exact (setIntegral_congr_ae (F.le s _ hA) (hXY.symm.mono fun _ he _ => he)).trans
    (setIntegral_condExp (F.le s) hXi hA)

/-- The normalized transport applies to spatial pairings whose
mass bounds hold almost surely at the two observation times. -/
theorem condExp_likelihoodMeasure_ratio_ae
    {ι : Type} [Preorder ι] (F : Filtration ι mΩ) {D : ι → Ω → ℝ}
    (hD : Martingale D F P) {s t T : ι} (hst : s ≤ t) (htT : t ≤ T)
    (h₀ : ∀ r ω, 0 ≤ D r ω) (hT : (∫ ω, D T ω ∂P) = 1)
    {X Y : Ω → ℝ} (hX : StronglyMeasurable[F t] X) (hY : StronglyMeasurable[F s] Y)
    {B : ℝ} (hB : 0 ≤ B) (hXb : ∀ᵐ ω ∂P, |X ω| ≤ B * D t ω)
    (hYb : ∀ᵐ ω ∂P, |Y ω| ≤ B * D s ω) (hXY : P[X | F s] =ᵐ[P] Y) :
    let Q := likelihoodMeasure P (D T)
    Q[(fun ω => X ω / D t ω) | F s] =ᵐ[Q] fun ω => Y ω / D s ω := by
  let Q := likelihoodMeasure P (D T)
  let clamp (r : ι) (f : Ω → ℝ) (ω : Ω) :=
    if |f ω| ≤ B * D r ω then f ω else 0
  have hMeas (r : ι) {f : Ω → ℝ} (hf : StronglyMeasurable[F r] f) :
      StronglyMeasurable[F r] (clamp r f) :=
    (hf.measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf.measurable)
      ((hD.1 r).measurable.const_mul B))
      measurable_const).stronglyMeasurable
  have hBound (r : ι) (f : Ω → ℝ) (ω : Ω) : |clamp r f ω| ≤ B * D r ω := by
    by_cases h : |f ω| ≤ B * D r ω
    · simpa only [clamp, if_pos h] using h
    · simp only [clamp, if_neg h, abs_zero]
      exact mul_nonneg hB (h₀ r ω)
  have hEq (r : ι) {f : Ω → ℝ} (hf : ∀ᵐ ω ∂P, |f ω| ≤ B * D r ω) :
      clamp r f =ᵐ[P] f := hf.mono fun ω h => if_pos h
  have h := condExp_likelihoodMeasure_ratio F hD hst htT h₀ hT
    (hMeas t hX) (hMeas s hY) hB (hBound t X) (hBound s Y)
    ((condExp_congr_ae (hEq t hXb)).trans (hXY.trans (hEq s hYb).symm))
  have hAC : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hXt : (fun ω => clamp t X ω / D t ω) =ᵐ[Q] fun ω => X ω / D t ω :=
    ((hEq t hXb).filter_mono hAC.ae_le).mono fun _ he => congrArg (· / _) he
  have hYs : (fun ω => clamp s Y ω / D s ω) =ᵐ[Q] fun ω => Y ω / D s ω :=
    ((hEq s hYb).filter_mono hAC.ae_le).mono fun _ he => congrArg (· / _) he
  exact (condExp_congr_ae hXt.symm).trans (h.trans hYs)

end SBM
