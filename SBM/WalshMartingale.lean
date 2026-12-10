import SBM.PredictableDensity
import Mathlib.Probability.Martingale.Basic

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The conditional mean of an adapted coefficient times a future rectangle
increment vanishes. -/
theorem WhiteNoise.condExp_mul_value_eq_zero (W : WhiteNoise F) (r : Rectangle)
    {X : Ω → ℝ} (hX : Measurable[F.filtration r.start] X) (hLp : MemLp X 2 P) :
    P[(fun ω => X ω * W.value r ω) | F.filtration r.start] =ᵐ[P] 0 := by
  have hi := (W.memLp_mul_value_of_past r hX hLp).integrable (by norm_num)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.filtration.le r.start) hi ?_ ?_
    stronglyMeasurable_zero.aestronglyMeasurable
  · exact fun _ _ _ => integrableOn_zero
  · intro A hA _
    have hAX := hX.indicator hA
    have hzero := W.integral_mul_value_of_past r hAX
    simp only [Pi.zero_apply, integral_zero]
    rw [← integral_indicator (F.filtration.le _ _ hA)]
    have hpoint (ω : Ω) :
        A.indicator (fun ω => X ω * W.value r ω) ω =
          A.indicator X ω * W.value r ω := by
      by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]
    simpa only [hpoint] using hzero.symm

theorem WhiteNoise.condExp_mul_value_eq_zero_of_le (W : WhiteNoise F)
    (r : Rectangle) {t : ℝ} (ht : t ≤ r.start) {X : Ω → ℝ}
    (hX : Measurable[F.filtration r.start] X) (hLp : MemLp X 2 P) :
    P[(fun ω => X ω * W.value r ω) | F.filtration t] =ᵐ[P] 0 := by
  refine (condExp_condExp_of_le (F.filtration.mono ht) (F.filtration.le r.start)).symm.trans ?_
  exact (condExp_congr_ae (W.condExp_mul_value_eq_zero r hX hLp)).trans
    (EventuallyEq.of_eq condExp_zero)

/-- Restrict a rectangle to the time by which it has been observed. -/
def Rectangle.until (r : Rectangle) (t : ℝ) : Rectangle :=
  { r with
    stop := max r.start (min r.stop t)
    start_le_stop := le_max_left _ _ }

/-- The conditional expectation of a single stochastic rectangle sum
truncates its noise increment at the conditioning time. -/
theorem WhiteNoise.condExp_mul_value_eq_until (W : WhiteNoise F)
    (r : Rectangle) (t : ℝ) {X : Ω → ℝ}
    (hX : Measurable[F.filtration r.start] X) (hLp : MemLp X 2 P) :
    P[(fun ω => X ω * W.value r ω) | F.filtration t] =ᵐ[P]
      (fun ω => X ω * W.value (r.until t) ω) := by
  by_cases hbefore : t ≤ r.start
  · have hregion : (r.until t).region = ∅ := by
      simp [Rectangle.region, Rectangle.until,
        max_eq_left ((min_le_right _ _).trans hbefore)]
    have hzero := W.value_eq_zero_ae_of_null_region (r.until t) (by simp [hregion])
    refine (W.condExp_mul_value_eq_zero_of_le r hbefore hX hLp).trans ?_
    filter_upwards [hzero] with ω hω
    change W.value (r.until t) ω = 0 at hω
    simp [hω]
  by_cases hafter : r.stop ≤ t
  · have hclip : r.until t = r := by
      simp [Rectangle.until, min_eq_left hafter, max_eq_right r.start_le_stop]
    have hXm := hX.mono (F.filtration.mono (r.start_le_stop.trans hafter)) le_rfl
    have hWm := (W.adapted r).mono (F.filtration.mono hafter) le_rfl
    have hi := (W.memLp_mul_value_of_past r hX hLp).integrable (by norm_num)
    rw [hclip, condExp_of_stronglyMeasurable (F.filtration.le t) (hXm.mul hWm).stronglyMeasurable hi]
  have hstart : r.start ≤ t := (lt_of_not_ge hbefore).le
  have hstop : t ≤ r.stop := (lt_of_not_ge hafter).le
  let a : Rectangle := { r with stop := t, start_le_stop := hstart }
  let b : Rectangle :=
    { r with
      start := t
      nonneg_start := r.nonneg_start.trans hstart
      start_le_stop := hstop }
  have hclip : r.until t = a := by
    simp [Rectangle.until, a, min_eq_right hstop, max_eq_right hstart]
  have hXm := hX.mono (F.filtration.mono hstart) le_rfl
  have hi₁ := (W.memLp_mul_value_of_past a hX hLp).integrable (by norm_num)
  have hi₂ := (W.memLp_mul_value_of_past b hXm hLp).integrable (by norm_num)
  have hsplit : (fun ω => X ω * W.value r ω) =ᵐ[P]
      (fun ω => X ω * W.value a ω) + (fun ω => X ω * W.value b ω) := by
    filter_upwards [W.value_split_time_ae r t hstart hstop] with ω hω
    change W.value r ω = W.value a ω + W.value b ω at hω
    change X ω * W.value r ω = X ω * W.value a ω + X ω * W.value b ω
    rw [hω, mul_add]
  rw [hclip]
  refine (condExp_congr_ae hsplit).trans ((condExp_add hi₁ hi₂ _).trans ?_)
  have hpast := condExp_of_stronglyMeasurable (F.filtration.le t)
    (hXm.mul (W.adapted a)).stronglyMeasurable hi₁
  have hfuture := W.condExp_mul_value_eq_zero b hXm hLp
  filter_upwards [hfuture] with ω hω
  change P[(fun ω => X ω * W.value b ω) | F.filtration t] ω = 0 at hω
  simp [hpast, hω]

private noncomputable def indicatorOnLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Set α) (hS : MeasurableSet S) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u => ((Lp.memLp u).indicator hS).toLp (S.indicator u)
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [((Lp.memLp (u + v)).indicator hS).coeFn_toLp,
          ((Lp.memLp u).indicator hS).coeFn_toLp, ((Lp.memLp v).indicator hS).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add (((Lp.memLp u).indicator hS).toLp (S.indicator u))
            (((Lp.memLp v).indicator hS).toLp (S.indicator v))] with z h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₅]
        change S.indicator (↑(u + v)) z = (((Lp.memLp u).indicator hS).toLp (S.indicator u)) z
          + (((Lp.memLp v).indicator hS).toLp (S.indicator v)) z
        rw [h₂, h₃]
        by_cases hz : z ∈ S
        · simp only [Set.indicator_of_mem hz]
          exact h₄
        · simp [Set.indicator_of_notMem hz]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • u)).indicator hS).coeFn_toLp,
          ((Lp.memLp u).indicator hS).coeFn_toLp, Lp.coeFn_smul c u,
          Lp.coeFn_smul c (((Lp.memLp u).indicator hS).toLp (S.indicator u))] with z h₁ h₂ h₃ h₄
        change (((Lp.memLp (c • u)).indicator hS).toLp (S.indicator (↑(c • u)))) z =
          (c • ((Lp.memLp u).indicator hS).toLp (S.indicator u)) z
        rw [h₁, h₄]
        change _ = c * (((Lp.memLp u).indicator hS).toLp (S.indicator u)) z
        rw [h₂]
        by_cases hz : z ∈ S
        · simp only [Set.indicator_of_mem hz]
          exact h₃
        · simp [Set.indicator_of_notMem hz] }
    1 (fun u => by
      change ‖((Lp.memLp u).indicator hS).toLp (S.indicator u)‖ ≤ 1 * ‖u‖
      rw [Lp.norm_toLp, one_mul, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_indicator_le _))

private theorem indicatorOnLp_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Set α) (hS : MeasurableSet S) (u : Lp ℝ 2 μ) :
    (indicatorOnLp S hS u : α → ℝ) =ᵐ[μ] S.indicator u :=
  ((Lp.memLp u).indicator hS).coeFn_toLp

/-- The predictable restriction set for a terminal time. -/
def timeCut (Ω : Type) (t : ℝ) : Set (Ω × SpaceTime) :=
  univ ×ˢ (Ioc (0 : ℝ) t ×ˢ (univ : Set ℝ))

omit [IsProbabilityMeasure P] in
theorem StochasticBasis.predictable_timeCut (F : StochasticBasis Ω P) (t : ℝ) :
    MeasurableSet[F.predictable] (timeCut Ω t) := by
  by_cases ht : 0 ≤ t
  · let r (n : ℕ) : Rectangle :=
      { noiseWindow n with stop := t, start_le_stop := ht }
    have hgen (n : ℕ) : MeasurableSet[F.predictable] (univ ×ˢ (r n).region) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨r n, univ, MeasurableSet.univ, rfl⟩)
    have heq : timeCut Ω t = ⋃ n, univ ×ˢ (r n).region := by
      ext z
      simp only [timeCut, mem_prod, mem_univ, true_and, and_true, mem_iUnion]
      refine ⟨fun hz => ?_, fun ⟨_, hz⟩ => hz.1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt |z.2.2|
      exact ⟨n, hz, (abs_lt.mp hn).1.le, (abs_lt.mp hn).2.le⟩
    rw [heq]
    letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
    exact MeasurableSet.iUnion hgen
  · have heq : timeCut Ω t = ∅ := by
      simp [timeCut, Ioc_eq_empty (show ¬ (0 : ℝ) < t from fun h => ht h.le)]
    rw [heq]
    exact @MeasurableSet.empty _ F.predictable

/-- Restrict a square-integrable integrand to a predictable event in
sample-space and space-time. -/
noncomputable def PredictableL2.restrict (g : PredictableL2 F) (S : Set (Ω × SpaceTime))
    (hS : MeasurableSet[F.predictable] S) : PredictableL2 F where
  val := S.indicator g.val
  predictable := g.predictable.indicator hS
  squareIntegrable := g.squareIntegrable.indicator (F.predictable_le _ hS)

/-- Cut an integrand at deterministic time before applying the terminal Walsh integral. -/
noncomputable def PredictableL2.restrictTime (g : PredictableL2 F) (t : ℝ) :
    PredictableL2 F := g.restrict (timeCut Ω t) (F.predictable_timeCut t)

omit [IsProbabilityMeasure P] in
private theorem restrict_toLp (g : PredictableL2 F) (S : Set (Ω × SpaceTime))
    (hS : MeasurableSet[F.predictable] S) :
    indicatorOnLp S (F.predictable_le _ hS) (g.squareIntegrable.toLp g.val) =
      (g.restrict S hS).squareIntegrable.toLp (g.restrict S hS).val := by
  apply Lp.ext
  filter_upwards [indicatorOnLp_ae S (F.predictable_le _ hS) (g.squareIntegrable.toLp g.val),
    g.squareIntegrable.coeFn_toLp, (g.restrict S hS).squareIntegrable.coeFn_toLp]
    with z hz₁ hz₂ hz₃
  rw [hz₁, hz₃]
  change S.indicator (g.squareIntegrable.toLp g.val) z = S.indicator g.val z
  by_cases hz : z ∈ S <;> simp [Set.indicator, hz, hz₂]

omit [IsProbabilityMeasure P] in
private theorem restrictTime_toLp (g : PredictableL2 F) (t : ℝ) :
    indicatorOnLp (timeCut Ω t) (F.predictable_le _ (F.predictable_timeCut t))
        (g.squareIntegrable.toLp g.val) =
      (g.restrictTime t).squareIntegrable.toLp (g.restrictTime t).val :=
  restrict_toLp g _ _

omit [MeasurableSpace Ω] in
private theorem rectangle_timeCut (r : Rectangle) (A : Set Ω) (t : ℝ) :
    timeCut Ω t ∩ (A ×ˢ r.region) = A ×ˢ (r.until t).region := by
  rw [timeCut, Rectangle.region, prod_inter_prod, univ_inter, prod_inter_prod, univ_inter,
    Ioc_inter_Ioc, sup_eq_right.mpr r.nonneg_start]
  change A ×ˢ (Ioc r.start (min t r.stop) ×ˢ r.spatial) =
    A ×ˢ (Ioc r.start (max r.start (min r.stop t)) ×ˢ r.spatial)
  by_cases h : r.start ≤ min t r.stop
  · have h' : r.start ≤ min r.stop t := by simpa only [min_comm t r.stop] using h
    rw [max_eq_right h', min_comm t r.stop]
  · have hleft : Ioc r.start (min t r.stop) = ∅ := Ioc_eq_empty (fun ht => h ht.le)
    have hright : Ioc r.start (max r.start (min r.stop t)) = ∅ := by
      rw [max_eq_left ((lt_of_not_ge (show ¬r.start ≤ min r.stop t from by simpa [min_comm] using h)).le)]
      simp
    rw [hleft, hright]

omit [IsProbabilityMeasure P] in
private theorem predictableL2_ext (g h : PredictableL2 F) (heq : g.val = h.val) : g = h := by
  cases g
  cases h
  cases heq
  rfl

private theorem restrictTime_elementary (r : Rectangle) (A : Set Ω)
    (hA : MeasurableSet[F.filtration r.start] A) (t : ℝ) :
    (PredictableL2.elementary r A hA).restrictTime t =
      PredictableL2.elementary (r.until t) A hA := by
  apply predictableL2_ext
  funext z
  change (timeCut Ω t).indicator ((A ×ˢ r.region).indicator (fun _ => (1 : ℝ))) z =
    (A ×ˢ (r.until t).region).indicator (fun _ => 1) z
  rw [← rectangle_timeCut]
  by_cases hC : z ∈ timeCut Ω t <;> by_cases hR : z ∈ A ×ˢ r.region <;>
    simp [Set.indicator, hC, hR]

private noncomputable def condProjection (F : StochasticBasis Ω P) (t : ℝ) :
    Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  (lpMeas ℝ ℝ (F.filtration t) 2 P).subtypeL.comp (condExpL2 ℝ ℝ (F.filtration.le t))

private theorem condProjection_ae (F : StochasticBasis Ω P) (t : ℝ) (u : Lp ℝ 2 P) :
    (condProjection F t u : Ω → ℝ) =ᵐ[P] P[(u : Ω → ℝ) | F.filtration t] := by
  have h := (Lp.memLp u).condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.filtration.le t)
  simpa only [Lp.toLp_coeFn] using h

theorem WhiteNoise.condExp_integral_eq_restrictTime (W : WhiteNoise F)
    (g : PredictableL2 F) (t : ℝ) :
    P[(W.walshIntegral.integral g : Ω → ℝ) | F.filtration t] =ᵐ[P]
      (W.walshIntegral.integral (g.restrictTime t) : Ω → ℝ) := by
  let L := (indicatorOnLp (μ := noiseProductMeasure P) (timeCut Ω t) (F.predictable_le _ (F.predictable_timeCut t))).prodMap
    (condProjection F t)
  have hpres : ∀ (r : Rectangle) (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A)
      (x : W.walshOperator.domain),
      x.val = (PredictableL2.elementary r A hA).squareIntegrable.toLp
        (PredictableL2.elementary r A hA).val →
      L (x.val, W.walshOperator x) ∈ W.walshOperator.graph := by
    intro r A hA x hx
    let e := PredictableL2.elementary r A hA
    have hval : W.walshOperator x = W.walshIntegral.integral e :=
      W.eq_walshIntegral_of_graph_mem e _ (hx ▸ W.walshOperator.mem_graph x)
    change (indicatorOnLp (timeCut Ω t)
      (F.predictable_le _ (F.predictable_timeCut t)) x.val, condProjection F t (W.walshOperator x)) ∈ _
    rw [hx, hval, restrictTime_toLp]
    have hcut := restrictTime_elementary (F := F) r A hA t
    rw [hcut]
    have hce : condProjection F t (W.walshIntegral.integral e) =
        W.walshIntegral.integral (PredictableL2.elementary (r.until t) A hA) := by
      apply Lp.ext
      let X : Ω → ℝ := A.indicator (fun _ => 1)
      have hX : Measurable[F.filtration r.start] X := measurable_const.indicator hA
      have hLp : MemLp X 2 P := memLp_indicator_const 2 (F.filtration.le _ _ hA) 1
        (Or.inr (measure_lt_top P A).ne)
      have hpoint (q : Rectangle) : A.indicator (W.value q) = fun ω => X ω * W.value q ω := by
        funext ω
        by_cases hω : ω ∈ A <;> simp [Set.indicator, X, hω]
      have hstart := W.walshIntegral.integral_elementary r A hA
      have hstop := W.walshIntegral.integral_elementary (r.until t) A hA
      rw [hpoint] at hstart hstop
      exact (condProjection_ae F t _).trans ((condExp_congr_ae hstart).trans
        ((W.condExp_mul_value_eq_until r t hX hLp).trans hstop.symm))
    change (_, condProjection F t (W.walshIntegral.integral e)) ∈ _
    rw [hce]
    exact W.walshIntegral_graph_mem _
  obtain ⟨x, hx₁, hx₂⟩ := (LinearPMap.mem_graph_iff _).mp (W.walshIntegral_graph_mem g)
  change x.val = g.squareIntegrable.toLp g.val at hx₁
  change W.walshOperator x = W.walshIntegral.integral g at hx₂
  have hgraph := W.walsh_graph_mem_of_elementary L hpres x
  change (indicatorOnLp (timeCut Ω t)
      (F.predictable_le _ (F.predictable_timeCut t)) x.val, condProjection F t (W.walshOperator x)) ∈ _ at hgraph
  rw [hx₁, hx₂, restrictTime_toLp] at hgraph
  have h := W.eq_walshIntegral_of_graph_mem (g.restrictTime t) _ hgraph
  exact (condProjection_ae F t _).symm.trans (EventuallyEq.of_eq (congrArg (fun y : Lp ℝ 2 P =>
    (y : Ω → ℝ)) h))

/-- This version of the Walsh integral truncated at time (t) is
measurable in the filtration at (t). -/
noncomputable def WhiteNoise.walshProcess (W : WhiteNoise F)
    (g : PredictableL2 F) (t : ℝ) : Ω → ℝ :=
  P[(W.walshIntegral.integral g : Ω → ℝ) | F.filtration t]

theorem WhiteNoise.walshProcess_ae_eq (W : WhiteNoise F) (g : PredictableL2 F) (t : ℝ) :
    W.walshProcess g t =ᵐ[P] (W.walshIntegral.integral (g.restrictTime t) : Ω → ℝ) :=
  W.condExp_integral_eq_restrictTime g t

theorem WhiteNoise.walshProcess_elementary_ae (W : WhiteNoise F) (r : Rectangle)
    (A : Set Ω) (hA : MeasurableSet[F.filtration r.start] A) (t : ℝ) :
    W.walshProcess (PredictableL2.elementary r A hA) t =ᵐ[P]
      A.indicator (W.value (r.until t)) := by
  refine (W.walshProcess_ae_eq _ t).trans ?_
  rw [restrictTime_elementary]
  exact W.walshIntegral.integral_elementary (r.until t) A hA

theorem WhiteNoise.walshProcess_martingale (W : WhiteNoise F) (g : PredictableL2 F) :
    Martingale (W.walshProcess g) F.filtration P :=
  martingale_condExp _ _ _

/-- The part of space-time strictly after the event's observation time. -/
def futureEvent {Ω : Type} (A : Set Ω) (s : ℝ) : Set (Ω × SpaceTime) :=
  A ×ˢ (Ioi s ×ˢ (univ : Set ℝ))

omit [IsProbabilityMeasure P] in
theorem StochasticBasis.predictable_futureEvent (F : StochasticBasis Ω P)
    (A : Set Ω) (s : ℝ) (hs : 0 ≤ s) (hA : MeasurableSet[F.filtration s] A) :
    MeasurableSet[F.predictable] (futureEvent A s) := by
  let r (n : ℕ) : Rectangle :=
    { noiseWindow n with
      start := s
      stop := s + n
      nonneg_start := hs
      start_le_stop := le_add_of_nonneg_right (Nat.cast_nonneg _) }
  have hgen (n : ℕ) : MeasurableSet[F.predictable] (A ×ˢ (r n).region) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨r n, A, hA, rfl⟩)
  have hset : futureEvent A s = ⋃ n, A ×ˢ (r n).region := by
    ext z
    simp only [futureEvent, mem_prod, mem_univ, and_true, mem_iUnion]
    refine ⟨fun ⟨hA', ht⟩ => ?_, fun ⟨_, hA', ht, _⟩ => ⟨hA', ht.1⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (z.2.1 - s) |z.2.2|)
    have htn : z.2.1 - s < n := (le_max_left _ _).trans_lt hn
    have hxn : |z.2.2| < n := (le_max_right _ _).trans_lt hn
    exact ⟨n, hA', ⟨ht, by linarith⟩, (abs_lt.mp hxn).1.le, (abs_lt.mp hxn).2.le⟩
  rw [hset]
  letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
  exact MeasurableSet.iUnion hgen

private noncomputable def futureProjection (F : StochasticBasis Ω P)
    (A : Set Ω) (s : ℝ) (hA : MeasurableSet[F.filtration s] A) :
    Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  (indicatorOnLp A (F.filtration.le _ _ hA)).comp
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 P) - condProjection F s)

private theorem futureProjection_ae (W : WhiteNoise F) (A : Set Ω) (s : ℝ)
    (hA : MeasurableSet[F.filtration s] A) (g : PredictableL2 F) :
    (futureProjection F A s hA (W.walshIntegral.integral g) : Ω → ℝ) =ᵐ[P]
      A.indicator (fun ω => W.walshIntegral.integral g ω -
        W.walshIntegral.integral (g.restrictTime s) ω) := by
  let u := W.walshIntegral.integral g
  let v := condProjection F s u
  change (indicatorOnLp A (F.filtration.le _ _ hA) (u - v) : Ω → ℝ) =ᵐ[P] _
  filter_upwards [indicatorOnLp_ae A (F.filtration.le _ _ hA) (u - v), Lp.coeFn_sub u v,
    (condProjection_ae F s u).trans (W.condExp_integral_eq_restrictTime g s)] with ω h₁ h₂ h₃
  rw [h₁]
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω]
    exact h₂.trans (by change u ω - v ω = _; rw [h₃])
  · simp [Set.indicator_of_notMem hω]

omit [IsProbabilityMeasure P] in
private theorem WhiteNoise.value_sub_until_ae (W : WhiteNoise F)
    (r : Rectangle) (s : ℝ) (hs : s ≤ r.stop) :
    let q : Rectangle := { r with
      start := max r.start s
      nonneg_start := r.nonneg_start.trans (le_max_left _ _)
      start_le_stop := max_le r.start_le_stop hs }
    ∀ᵐ ω ∂P, W.value r ω - W.value (r.until s) ω = W.value q ω := by
  by_cases h : s ≤ r.start
  · have hregion : (r.until s).region = ∅ := by
      simp [Rectangle.region, Rectangle.until, max_eq_left ((min_le_right _ _).trans h)]
    have hzero := W.value_eq_zero_ae_of_null_region (r.until s) (by simp [hregion])
    dsimp only
    filter_upwards [hzero] with ω hω
    change W.value (r.until s) ω = 0 at hω
    simp [hω, max_eq_left h]
  · let a : Rectangle := { r with stop := s, start_le_stop := (lt_of_not_ge h).le }
    let b : Rectangle :=
      { r with
        start := s
        nonneg_start := r.nonneg_start.trans (lt_of_not_ge h).le
        start_le_stop := hs }
    have hclip : r.until s = a := by
      simp [Rectangle.until, a, min_eq_right hs, max_eq_right (lt_of_not_ge h).le]
    dsimp only
    filter_upwards [W.value_split_time_ae r s (lt_of_not_ge h).le hs] with ω hω
    change W.value r ω = W.value a ω + W.value b ω at hω
    have hq : ({ r with
        start := max r.start s
        nonneg_start := r.nonneg_start.trans (le_max_left _ _)
        start_le_stop := max_le r.start_le_stop hs } : Rectangle) = b := by
      simp [b, max_eq_right (lt_of_not_ge h).le]
    rw [hclip, hq, hω]
    ring

/-- Locality after a deterministic time: selecting a past event selects
the corresponding Walsh integral of the future integrand. -/
theorem WhiteNoise.integral_futureEvent (W : WhiteNoise F) (g : PredictableL2 F)
    (A : Set Ω) (s : ℝ) (hs : 0 ≤ s) (hA : MeasurableSet[F.filtration s] A) :
    (W.walshIntegral.integral (g.restrict (futureEvent A s)
      (F.predictable_futureEvent A s hs hA)) : Ω → ℝ) =ᵐ[P]
      A.indicator (fun ω => W.walshIntegral.integral g ω -
        W.walshIntegral.integral (g.restrictTime s) ω) := by
  let S := futureEvent A s
  have hS := F.predictable_futureEvent A s hs hA
  let cut := indicatorOnLp (μ := noiseProductMeasure P) S (F.predictable_le _ hS)
  let L := cut.prodMap (futureProjection F A s hA)
  have helem : ∀ (r : Rectangle) (B : Set Ω) (hB : MeasurableSet[F.filtration r.start] B)
      (x : W.walshOperator.domain),
      x.val = (PredictableL2.elementary r B hB).squareIntegrable.toLp
        (PredictableL2.elementary r B hB).val →
      L (x.val, W.walshOperator x) ∈ W.walshOperator.graph := by
    intro r B hB x hx
    let e := PredictableL2.elementary r B hB
    have hy : W.walshOperator x = W.walshIntegral.integral e :=
      W.eq_walshIntegral_of_graph_mem e _ (hx ▸ W.walshOperator.mem_graph x)
    change (cut x.val, futureProjection F A s hA (W.walshOperator x)) ∈ _
    rw [hx, hy]
    change (indicatorOnLp S (F.predictable_le _ hS) _, _) ∈ _
    rw [restrict_toLp e S hS]
    by_cases hlate : r.stop ≤ s
    · have he : (e.restrict S hS).val = 0 := by
        funext z
        change S.indicator ((B ×ˢ r.region).indicator (fun _ => (1 : ℝ))) z = 0
        by_cases h₁ : z ∈ S <;> by_cases h₂ : z ∈ B ×ˢ r.region
        · exact False.elim (not_lt_of_ge (h₂.2.1.2.trans hlate) h₁.2.1)
        · simp [Set.indicator, h₁, h₂]
        · simp [Set.indicator, h₁]
        · simp [Set.indicator, h₁]
      have hclip : r.until s = r := by
        simp [Rectangle.until, min_eq_left hlate, max_eq_right r.start_le_stop]
      have hcut : e.restrictTime s = e := by
        simpa only [e, hclip] using restrictTime_elementary r B hB s
      have hl : (e.restrict S hS).squareIntegrable.toLp (e.restrict S hS).val = 0 := by
        apply Lp.ext
        filter_upwards [(e.restrict S hS).squareIntegrable.coeFn_toLp,
          Lp.coeFn_zero ℝ 2 (noiseProductMeasure P)] with z hz hz'
        rw [hz, hz', he]
      have hr : futureProjection F A s hA (W.walshIntegral.integral e) = 0 := by
        apply Lp.ext
        filter_upwards [futureProjection_ae W A s hA e, Lp.coeFn_zero ℝ 2 P] with z hz hz'
        simp [hz, hcut]
      rw [hl, hr]
      exact W.walshOperator.graph.zero_mem
    · have hs' : s ≤ r.stop := (lt_of_not_ge hlate).le
      let q : Rectangle := { r with
        start := max r.start s
        nonneg_start := r.nonneg_start.trans (le_max_left _ _)
        start_le_stop := max_le r.start_le_stop hs' }
      have hAB : MeasurableSet[F.filtration q.start] (A ∩ B) :=
        (F.filtration.mono (le_max_right r.start s) _ hA).inter
          (F.filtration.mono (le_max_left r.start s) _ hB)
      let d := PredictableL2.elementary q (A ∩ B) hAB
      have hset : S ∩ (B ×ˢ r.region) = (A ∩ B) ×ˢ q.region := by
        ext z
        simp only [S, futureEvent, q, Rectangle.region, mem_inter_iff, mem_prod, mem_Ioi,
          mem_Ioc, mem_univ, and_true, max_lt_iff]
        tauto
      have hcut : e.restrict S hS = d := by
        apply predictableL2_ext
        funext z
        change S.indicator ((B ×ˢ r.region).indicator (fun _ => (1 : ℝ))) z =
          ((A ∩ B) ×ˢ q.region).indicator (fun _ => 1) z
        rw [← hset]
        by_cases h₁ : z ∈ S <;> by_cases h₂ : z ∈ B ×ˢ r.region <;> simp [Set.indicator, h₁, h₂]
      have hcutTime := restrictTime_elementary r B hB s
      have hEq : futureProjection F A s hA (W.walshIntegral.integral e) =
          W.walshIntegral.integral d := by
        apply Lp.ext
        filter_upwards [futureProjection_ae W A s hA e,
          W.walshIntegral.integral_elementary r B hB,
          W.walshIntegral.integral_elementary (r.until s) B hB,
          W.walshIntegral.integral_elementary q (A ∩ B) hAB,
          W.value_sub_until_ae r s hs'] with ω h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₄]
        change W.value r ω - W.value (r.until s) ω = W.value q ω at h₅
        rw [show e.restrictTime s = _ from hcutTime]
        by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;>
          simp [Set.indicator, e, ha, hb, h₂, h₃, h₅]
      rw [hcut, hEq]
      exact W.walshIntegral_graph_mem d
  obtain ⟨x, hx₁, hx₂⟩ := (LinearPMap.mem_graph_iff _).mp (W.walshIntegral_graph_mem g)
  change x.val = g.squareIntegrable.toLp g.val at hx₁
  change W.walshOperator x = W.walshIntegral.integral g at hx₂
  have hgraph := W.walsh_graph_mem_of_elementary L helem x
  change (indicatorOnLp S (F.predictable_le _ hS) x.val,
    futureProjection F A s hA (W.walshOperator x)) ∈ _ at hgraph
  rw [hx₁, hx₂, restrict_toLp g S hS] at hgraph
  rw [← W.eq_walshIntegral_of_graph_mem (g.restrict S hS) _ hgraph]
  exact futureProjection_ae W A s hA g

omit [IsProbabilityMeasure P] in
private theorem restrictTime_restrictTime (g : PredictableL2 F) {s t : ℝ} (hst : s ≤ t) :
    (g.restrictTime t).restrictTime s = g.restrictTime s := by
  apply predictableL2_ext
  funext z
  have hsub : timeCut Ω s ⊆ timeCut Ω t :=
    fun _ hz => ⟨hz.1, ⟨hz.2.1.1, hz.2.1.2.trans hst⟩, hz.2.2⟩
  change (timeCut Ω s).indicator ((timeCut Ω t).indicator g.val) z =
    (timeCut Ω s).indicator g.val z
  by_cases hz : z ∈ timeCut Ω s
  · simp [Set.indicator_of_mem, hz, hsub hz]
  · simp [Set.indicator_of_notMem hz]

theorem WhiteNoise.integral_mul_walshIntegral (W : WhiteNoise F) (g h : PredictableL2 F) :
    (∫ ω, W.walshIntegral.integral g ω * W.walshIntegral.integral h ω ∂P) =
      ∫ z, g.val z * h.val z ∂noiseProductMeasure P := by
  have hInner := W.inner_walshIntegral g h
  simp only [L2.inner_def, RCLike.inner_apply, conj_trivial] at hInner
  calc
    _ = ∫ z, h.squareIntegrable.toLp h.val z * g.squareIntegrable.toLp g.val z
        ∂noiseProductMeasure P := by
      simpa only [mul_comm] using hInner
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [g.squareIntegrable.coeFn_toLp, h.squareIntegrable.coeFn_toLp] with z hz hz'
      rw [hz, hz', mul_comm]

theorem WhiteNoise.integral_sq_walshIntegral (W : WhiteNoise F) (g : PredictableL2 F) :
    (∫ ω, W.walshIntegral.integral g ω ^ 2 ∂P) =
      ∫ z, g.val z ^ 2 ∂noiseProductMeasure P := by
  simpa only [pow_two] using W.integral_mul_walshIntegral g g

/-- The conditional cross isometry tested against a past event. -/
theorem WhiteNoise.setIntegral_mul_walsh_increment (W : WhiteNoise F) (g h : PredictableL2 F)
    (A : Set Ω) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hA : MeasurableSet[F.filtration s] A) :
    (∫ ω in A, (W.walshProcess g t ω - W.walshProcess g s ω) *
      (W.walshProcess h t ω - W.walshProcess h s ω) ∂P) =
      ∫ z in (futureEvent A s ∩ timeCut Ω t), g.val z * h.val z ∂noiseProductMeasure P := by
  let S := futureEvent A s
  have hS := F.predictable_futureEvent A s hs hA
  let d := (g.restrictTime t).restrict S hS
  let e := (h.restrictTime t).restrict S hS
  have hG := W.integral_futureEvent (g.restrictTime t) A s hs hA
  have hH := W.integral_futureEvent (h.restrictTime t) A s hs hA
  rw [restrictTime_restrictTime g hst] at hG
  rw [restrictTime_restrictTime h hst] at hH
  rw [← integral_indicator (F.filtration.le _ _ hA)]
  calc
    _ = ∫ ω, W.walshIntegral.integral d ω * W.walshIntegral.integral e ω ∂P := by
      apply integral_congr_ae
      filter_upwards [hG, hH, W.walshProcess_ae_eq g t, W.walshProcess_ae_eq g s,
        W.walshProcess_ae_eq h t, W.walshProcess_ae_eq h s] with ω hG' hH' hgt hgs hht hhs
      change A.indicator (fun ω => (W.walshProcess g t ω - W.walshProcess g s ω) *
        (W.walshProcess h t ω - W.walshProcess h s ω)) ω =
        W.walshIntegral.integral ((g.restrictTime t).restrict S hS) ω *
        W.walshIntegral.integral ((h.restrictTime t).restrict S hS) ω
      rw [hG', hH']
      by_cases hω : ω ∈ A <;> simp [Set.indicator, hω, hgt, hgs, hht, hhs]
    _ = ∫ z, d.val z * e.val z ∂noiseProductMeasure P := W.integral_mul_walshIntegral d e
    _ = _ := by
      rw [← integral_indicator ((F.predictable_le _ hS).inter
        (F.predictable_le _ (F.predictable_timeCut t)))]
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      change S.indicator ((timeCut Ω t).indicator g.val) z *
        S.indicator ((timeCut Ω t).indicator h.val) z =
          (S ∩ timeCut Ω t).indicator (fun z => g.val z * h.val z) z
      by_cases h₁ : z ∈ S <;> by_cases h₂ : z ∈ timeCut Ω t <;> simp [Set.indicator, h₁, h₂]

/-- The conditional second moment equals the energy on the past event and
the time interval. -/
theorem WhiteNoise.setIntegral_sq_walsh_increment (W : WhiteNoise F) (g : PredictableL2 F)
    (A : Set Ω) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hA : MeasurableSet[F.filtration s] A) :
    (∫ ω in A, (W.walshProcess g t ω - W.walshProcess g s ω) ^ 2 ∂P) =
      ∫ z in (futureEvent A s ∩ timeCut Ω t), g.val z ^ 2 ∂noiseProductMeasure P := by
  simpa only [pow_two] using W.setIntegral_mul_walsh_increment g g A hs hst hA

end SBM
