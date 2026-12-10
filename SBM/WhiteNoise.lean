import SBM.Statement
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem Rectangle.measurableSet_region (r : Rectangle) : MeasurableSet r.region :=
  measurableSet_Ioc.prod r.measurable_spatial

theorem Rectangle.region_subset_positiveTime (r : Rectangle) :
    r.region ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
  fun _ hp => ⟨r.nonneg_start.trans_lt hp.1.1, mem_univ _⟩

theorem Rectangle.intensity_region (r : Rectangle) :
    intensity r.region = ENNReal.ofReal (r.stop - r.start) * volume r.spatial := by
  rw [intensity, Measure.restrict_apply r.measurableSet_region,
    inter_eq_left.mpr r.region_subset_positiveTime]
  change (volume.prod volume) (Ioc r.start r.stop ×ˢ r.spatial) = _
  rw [Measure.prod_prod, Real.volume_Ioc]

theorem rectangleCovariance_eq (r q : Rectangle) :
    rectangleCovariance r q =
      max (min r.stop q.stop - max r.start q.start) 0 * (volume (r.spatial ∩ q.spatial)).toReal := by
  rw [rectangleCovariance, intensity, Measure.restrict_apply
    (r.measurableSet_region.inter q.measurableSet_region),
    inter_eq_left.mpr (inter_subset_left.trans r.region_subset_positiveTime)]
  unfold Rectangle.region
  rw [prod_inter_prod, Ioc_inter_Ioc]
  change ((volume.prod volume) (Ioc _ _ ×ˢ (r.spatial ∩ q.spatial))).toReal = _
  rw [Measure.prod_prod, Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_ofReal']

theorem Rectangle.intensity_region_lt_top (r : Rectangle) : intensity r.region < ∞ := by
  rw [r.intensity_region]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top r.finite_spatial

/-- The covariance matrix is the Gram matrix of the deterministic rectangle
indicators in Lebesgue square-integrable space-time. -/
theorem rectangleCovariance_quadratic_eq_integral (n : ℕ)
    (R : Fin n → Rectangle) (a : Fin n → ℝ) :
    (∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j)) =
      ∫ z, (∑ i, (R i).region.indicator (fun _ => a i) z) ^ 2 ∂intensity := by
  classical
  have hInt (i j : Fin n) :
      Integrable (((R i).region ∩ (R j).region).indicator (fun _ => a i * a j)) intensity := by
    rw [integrable_indicator_iff ((R i).measurableSet_region.inter (R j).measurableSet_region)]
    have hfin : intensity ((R i).region ∩ (R j).region) < ∞ :=
      (measure_mono inter_subset_left).trans_lt (R i).intensity_region_lt_top
    letI : IsFiniteMeasure (intensity.restrict ((R i).region ∩ (R j).region)) :=
      ⟨by simpa using hfin⟩
    exact integrable_const _
  have hpoint (z : SpaceTime) :
      (∑ i, (R i).region.indicator (fun _ => a i) z) ^ 2 =
        ∑ i, ∑ j, ((R i).region ∩ (R j).region).indicator (fun _ => a i * a j) z := by
    rw [pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    by_cases hi : z ∈ (R i).region <;> by_cases hj : z ∈ (R j).region <;>
      simp [Set.indicator, hi, hj]
  simp_rw [hpoint]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ (fun j _ => hInt i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ ((R i).measurableSet_region.inter (R j).measurableSet_region)]
    simp [rectangleCovariance, measureReal_def, smul_eq_mul, mul_comm]
  · exact fun i _ => integrable_finset_sum _ (fun j _ => hInt i j)

theorem rectangleCovariance_quadratic_nonneg (n : ℕ)
    (R : Fin n → Rectangle) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j) := by
  rw [rectangleCovariance_quadratic_eq_integral]
  exact integral_nonneg fun _ => sq_nonneg _

theorem StochasticBasis.predictable_le (F : StochasticBasis Ω P) :
    F.predictable ≤ (inferInstance : MeasurableSpace (Ω × SpaceTime)) := by
  apply MeasurableSpace.generateFrom_le
  intro E hE
  rcases hE with ⟨r, A, hA, rfl⟩ | ⟨A, B, hA, hB, rfl⟩
  · exact (F.filtration.le _ _ hA).prod r.measurableSet_region
  · exact (F.filtration.le _ _ hA).prod ((measurableSet_singleton _).prod hB)

/-- Evaluating a predictable field at one point only uses the information
available in the filtration at that point's time. -/
theorem StochasticBasis.measurable_predictable_eval (F : StochasticBasis Ω P)
    (t x : ℝ) (ht : 0 ≤ t) :
    Measurable[F.filtration t, F.predictable] (fun ω => (ω, t, x)) := by
  refine @measurable_generateFrom _ _ (F.filtration t) _ _ ?_
  intro E hE
  rcases hE with ⟨r, A, hA, rfl⟩ | ⟨A, B, hA, hB, rfl⟩
  · by_cases hr : (t, x) ∈ r.region
    · have hpre : (fun ω : Ω => (ω, t, x)) ⁻¹' (A ×ˢ r.region) = A := by
        ext ω
        simp [hr]
      rw [hpre]
      exact F.filtration.mono hr.1.1.le _ hA
    · have hpre : (fun ω : Ω => (ω, t, x)) ⁻¹' (A ×ˢ r.region) = ∅ := by
        ext ω
        simp [hr]
      rw [hpre]
      exact @MeasurableSet.empty Ω (F.filtration t)
  · by_cases hb : (t, x) ∈ ({0} ×ˢ B)
    · have hpre : (fun ω : Ω => (ω, t, x)) ⁻¹' (A ×ˢ ({0} ×ˢ B)) = A := by
        ext ω
        simp [hb]
      rw [hpre]
      exact F.filtration.mono ht _ hA
    · have hpre : (fun ω : Ω => (ω, t, x)) ⁻¹' (A ×ˢ ({0} ×ˢ B)) = ∅ := by
        ext ω
        simp [hb]
      rw [hpre]
      exact @MeasurableSet.empty Ω (F.filtration t)

theorem IsSolution.measurable_at {F : StochasticBasis Ω P} {W : WhiteNoise F}
    {I : WalshIntegral W} {f : ℝ → ℝ} {u : Field Ω} (hu : IsSolution I f u)
    (t x : ℝ) (ht : 0 ≤ t) : Measurable[F.filtration t] (fun ω => u ω t x) :=
  hu.1.comp (F.measurable_predictable_eval t x ht)

theorem WhiteNoise.measurable_value {F : StochasticBasis Ω P} (W : WhiteNoise F)
    (r : Rectangle) : Measurable (W.value r) :=
  (W.adapted r).mono (F.filtration.le _) le_rfl

/-- Deterministic rectangle sums obey the white-noise isometry. -/
theorem WhiteNoise.integral_sq_sum {F : StochasticBasis Ω P} (W : WhiteNoise F)
    (n : ℕ) (R : Fin n → Rectangle) (a : Fin n → ℝ) :
    (∫ ω, (∑ i, a i * W.value (R i) ω) ^ 2 ∂P) =
      ∫ z, (∑ i, (R i).region.indicator (fun _ => a i) z) ^ 2 ∂intensity := by
  let variance := ∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j)
  let X := fun ω => ∑ i, a i * W.value (R i) ω
  have hX : Measurable X :=
    Finset.measurable_sum _ (fun i _ => (W.measurable_value (R i)).const_mul (a i))
  have hmap : Measure.map X P = gaussianReal 0 variance.toNNReal := W.gaussian n R a
  have hmoment :
      (∫ x, x ^ 2 ∂gaussianReal 0 variance.toNNReal) = variance := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := variance.toNNReal)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    have hnonneg : 0 ≤ variance := rectangleCovariance_quadratic_nonneg n R a
    rw [Real.coe_toNNReal _ hnonneg] at h
    simpa only [integral_id_gaussianReal, sub_zero] using h
  change (∫ ω, X ω ^ 2 ∂P) = _
  calc
    _ = ∫ x, x ^ 2 ∂gaussianReal 0 variance.toNNReal := by
      rw [← hmap, integral_map hX.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)]
    _ = variance := hmoment
    _ = _ := rectangleCovariance_quadratic_eq_integral n R a

theorem WhiteNoise.map_value {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r : Rectangle) :
    Measure.map (W.value r) P = gaussianReal 0 (rectangleCovariance r r).toNNReal := by
  simpa using W.gaussian 1 (fun _ => r) (fun _ => 1)

theorem WhiteNoise.memLp_value {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r : Rectangle) : MemLp (W.value r) 2 P := by
  change MemLp (id ∘ W.value r) 2 P
  rw [← memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (W.measurable_value r).aemeasurable, W.map_value]
  exact memLp_id_gaussianReal' 2 (by simp)

theorem WhiteNoise.integral_value {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r : Rectangle) : (∫ ω, W.value r ω ∂P) = 0 := by
  rw [← integral_map (W.measurable_value r).aemeasurable (f := fun x : ℝ => x)
    measurable_id.aestronglyMeasurable, W.map_value, integral_id_gaussianReal]

/-- An observable at a rectangle's start is independent of its noise increment. -/
theorem WhiteNoise.indepFun_of_past {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r : Rectangle) {X : Ω → ℝ}
    (hX : Measurable[F.filtration r.start] X) :
    IndepFun X (W.value r) P := by
  have hfuture :=
    W.independentFuture r.start r.nonneg_start 1 (fun _ => r) (fun _ => le_rfl)
  let G : Ω → Fin 1 → ℝ := fun ω _ => W.value r ω
  have heval : Measurable[MeasurableSpace.comap G inferInstance] (W.value r) := by
    change Measurable[MeasurableSpace.comap G inferInstance]
      ((fun f : Fin 1 → ℝ => f 0) ∘ G)
    exact (measurable_pi_apply (0 : Fin 1)).comp (comap_measurable G)
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left hfuture hX.comap_le) heval.comap_le

/-- Multiplying a noise increment by a past-measurable coefficient preserves
its zero mean. This is the elementary martingale cancellation. -/
theorem WhiteNoise.integral_mul_value_of_past {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r : Rectangle) {X : Ω → ℝ}
    (hX : Measurable[F.filtration r.start] X) :
    (∫ ω, X ω * W.value r ω ∂P) = 0 := by
  rw [(W.indepFun_of_past r hX).integral_fun_mul_eq_mul_integral
    (hX.mono (F.filtration.le _) le_rfl).aestronglyMeasurable
    (W.measurable_value r).aestronglyMeasurable, W.integral_value, mul_zero]

theorem WhiteNoise.integral_sq_value {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r : Rectangle) :
    (∫ ω, W.value r ω ^ 2 ∂P) = (intensity r.region).toReal := by
  calc
    _ = ∫ z, (r.region.indicator (fun _ => (1 : ℝ)) z) ^ 2 ∂intensity := by
      simpa using W.integral_sq_sum 1 (fun _ => r) (fun _ => 1)
    _ = _ := by
      change _ = intensity.real r.region
      rw [← integral_indicator_one r.measurableSet_region]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        by_cases hz : z ∈ r.region <;> simp [Set.indicator, hz]

/-- The elementary isometry for a past-measurable random coefficient. -/
theorem WhiteNoise.integral_sq_mul_value_of_past {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r : Rectangle) {X : Ω → ℝ}
    (hX : Measurable[F.filtration r.start] X) :
    (∫ ω, (X ω * W.value r ω) ^ 2 ∂P) =
      (∫ ω, X ω ^ 2 ∂P) * (intensity r.region).toReal := by
  have hX' := (hX.mono (F.filtration.le _) le_rfl).pow_const (2 : ℕ)
  have hW' := (W.measurable_value r).pow_const (2 : ℕ)
  have hIndep : IndepFun (fun ω => X ω ^ 2) (fun ω => W.value r ω ^ 2) P :=
    (W.indepFun_of_past r hX).comp (measurable_id.pow_const (2 : ℕ))
      (measurable_id.pow_const (2 : ℕ))
  simp_rw [mul_pow]
  rw [hIndep.integral_fun_mul_eq_mul_integral hX'.aestronglyMeasurable
    hW'.aestronglyMeasurable, W.integral_sq_value]

theorem WhiteNoise.memLp_mul_value_of_past {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r : Rectangle) {X : Ω → ℝ}
    (hX : Measurable[F.filtration r.start] X) (hLp : MemLp X 2 P) :
    MemLp (fun ω => X ω * W.value r ω) 2 P := by
  rw [memLp_two_iff_integrable_sq
    ((hX.mono (F.filtration.le _) le_rfl).mul (W.measurable_value r)).aestronglyMeasurable]
  simp_rw [mul_pow]
  exact ((W.indepFun_of_past r hX).comp (measurable_id.pow_const (2 : ℕ))
    (measurable_id.pow_const (2 : ℕ))).integrable_mul hLp.integrable_sq
      (W.memLp_value r).integrable_sq

/-- Distinct time intervals are orthogonal even with random coefficients
measurable before the respective increments. -/
theorem WhiteNoise.integral_mul_disjoint_time {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r q : Rectangle) (horder : r.stop ≤ q.start) {X Y : Ω → ℝ}
    (hX : Measurable[F.filtration r.start] X)
    (hY : Measurable[F.filtration q.start] Y) :
    (∫ ω, (X ω * W.value r ω) * (Y ω * W.value q ω) ∂P) = 0 := by
  have hX' := hX.mono (F.filtration.mono (r.start_le_stop.trans horder)) le_rfl
  have hr := (W.adapted r).mono (F.filtration.mono horder) le_rfl
  simpa only [mul_assoc] using W.integral_mul_value_of_past q ((hX'.mul hr).mul hY)

/-- Gaussian rectangle covariance, recovered from the second-moment isometry
by polarization. -/
theorem WhiteNoise.integral_mul_value {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r q : Rectangle) :
    (∫ ω, W.value r ω * W.value q ω ∂P) = rectangleCovariance r q := by
  have hsum := W.integral_sq_sum 2 ![r, q] ![1, 1]
  rw [← rectangleCovariance_quadratic_eq_integral] at hsum
  have hsym : rectangleCovariance q r = rectangleCovariance r q := by
    unfold rectangleCovariance
    rw [inter_comm]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hsym] at hsum
  have hr := (W.memLp_value r).integrable_sq
  have hq := (W.memLp_value q).integrable_sq
  have hrq := (W.memLp_value r).integrable_mul (W.memLp_value q)
  have hdouble : Integrable (fun ω => 2 * (W.value r ω * W.value q ω)) P :=
    hrq.const_mul 2
  have hpoint (ω : Ω) : (W.value r ω + W.value q ω) ^ 2 =
      (W.value r ω ^ 2 + 2 * (W.value r ω * W.value q ω)) + W.value q ω ^ 2 := by
    ring
  simp_rw [hpoint] at hsum
  change (∫ ω, ((fun ω => W.value r ω ^ 2) + (fun ω => 2 * (W.value r ω * W.value q ω))) ω
    + W.value q ω ^ 2 ∂P) = _ at hsum
  rw [integral_add (hr.add hdouble) hq] at hsum
  simp only [Pi.add_apply] at hsum
  rw [integral_add hr hdouble,
    integral_const_mul, W.integral_sq_value, W.integral_sq_value] at hsum
  simp only [rectangleCovariance, inter_self] at hsum ⊢
  linarith

/-- The cross term for two rectangles that start at the same time. -/
theorem WhiteNoise.integral_mul_same_start {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r q : Rectangle) (hstarts : r.start = q.start) {X Y : Ω → ℝ}
    (hX : Measurable[F.filtration r.start] X)
    (hY : Measurable[F.filtration q.start] Y) :
    (∫ ω, (X ω * W.value r ω) * (Y ω * W.value q ω) ∂P) =
      (∫ ω, X ω * Y ω ∂P) * rectangleCovariance r q := by
  let R : Fin 2 → Rectangle := ![r, q]
  let G : Ω → Fin 2 → ℝ := fun ω i => W.value (R i) ω
  have htime (i : Fin 2) : r.start ≤ (R i).start := by
    fin_cases i <;> simp [R, hstarts]
  have hfuture := W.independentFuture r.start r.nonneg_start 2 R htime
  have hY' : Measurable[F.filtration r.start] Y := by simpa only [hstarts] using hY
  have hXY := hX.mul hY'
  have hnoise : Measurable[MeasurableSpace.comap G inferInstance]
      (fun ω => W.value r ω * W.value q ω) := by
    change Measurable[MeasurableSpace.comap G inferInstance]
      ((fun f : Fin 2 → ℝ => f 0 * f 1) ∘ G)
    exact ((measurable_pi_apply 0).mul (measurable_pi_apply 1)).comp (comap_measurable G)
  have hindep : IndepFun (fun ω => X ω * Y ω) (fun ω => W.value r ω * W.value q ω) P :=
    indep_of_indep_of_le_right
      (indep_of_indep_of_le_left hfuture hXY.comap_le) hnoise.comap_le
  calc
    _ = ∫ ω, (X ω * Y ω) * (W.value r ω * W.value q ω) ∂P :=
      integral_congr_ae (ae_of_all _ fun _ => mul_mul_mul_comm _ _ _ _)
    _ = _ := by
      rw [hindep.integral_fun_mul_eq_mul_integral
        (hXY.mono (F.filtration.le _) le_rfl).aestronglyMeasurable
        ((W.measurable_value r).mul (W.measurable_value q)).aestronglyMeasurable,
        W.integral_mul_value]

/-- A linear combination with zero variance vanishes almost surely.
In particular this applies to the error of additive decompositions. -/
theorem WhiteNoise.sum_eq_zero_ae_of_variance_eq_zero
    {F : StochasticBasis Ω P} (W : WhiteNoise F)
    (n : ℕ) (R : Fin n → Rectangle) (a : Fin n → ℝ)
    (hzero : (∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j)) = 0) :
    ∀ᵐ ω ∂P, ∑ i, a i * W.value (R i) ω = 0 := by
  have hmeas : Measurable (fun ω => ∑ i, a i * W.value (R i) ω) :=
    Finset.measurable_sum _ (fun i _ => (W.measurable_value (R i)).const_mul (a i))
  have hlaw := W.gaussian n R a
  simp only [hzero, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  rw [ae_iff]
  have hset : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton 0).compl
  change P ((fun ω => ∑ i, a i * W.value (R i) ω) ⁻¹' ({0}ᶜ : Set ℝ)) = 0
  rw [← Measure.map_apply hmeas hset, hlaw]
  simp

theorem WhiteNoise.value_eq_zero_ae_of_null_region {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r : Rectangle) (hr : intensity r.region = 0) :
    W.value r =ᵐ[P] 0 := by
  have h := W.sum_eq_zero_ae_of_variance_eq_zero 1 (fun _ => r) (fun _ => 1) (by
    simp [rectangleCovariance, hr])
  simpa using h

/-- White noise is additive when a rectangle is cut at a deterministic time. -/
theorem WhiteNoise.value_split_time_ae {F : StochasticBasis Ω P} (W : WhiteNoise F)
    (r : Rectangle) (t : ℝ) (hstart : r.start ≤ t) (hstop : t ≤ r.stop) :
    let r₁ : Rectangle := { r with stop := t, start_le_stop := hstart }
    let r₂ : Rectangle := { r with
      start := t
      nonneg_start := r.nonneg_start.trans hstart
      start_le_stop := hstop }
    ∀ᵐ ω ∂P, W.value r ω = W.value r₁ ω + W.value r₂ ω := by
  dsimp only
  let r₁ : Rectangle := { r with stop := t, start_le_stop := hstart }
  let r₂ : Rectangle := { r with
    start := t
    nonneg_start := r.nonneg_start.trans hstart
    start_le_stop := hstop }
  have h := W.sum_eq_zero_ae_of_variance_eq_zero 3 ![r, r₁, r₂] ![1, -1, -1] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, rectangleCovariance_eq]
    dsimp [r₁, r₂]
    simp [hstart, hstop, r.start_le_stop, sub_nonneg]
    ring)
  filter_upwards [h] with ω hω
  rw [Fin.sum_univ_three] at hω
  change 1 * W.value r ω + -1 * W.value r₁ ω + -1 * W.value r₂ ω = 0 at hω
  change W.value r ω = W.value r₁ ω + W.value r₂ ω
  linarith

/-- The predictable rectangle isometry for two arbitrary time windows. -/
theorem WhiteNoise.integral_mul_predictable_rectangles {F : StochasticBasis Ω P}
    (W : WhiteNoise F) (r q : Rectangle) {X Y : Ω → ℝ}
    (hX : Measurable[F.filtration r.start] X)
    (hY : Measurable[F.filtration q.start] Y)
    (hXLp : MemLp X 2 P) (hYLp : MemLp Y 2 P) :
    (∫ ω, (X ω * W.value r ω) * (Y ω * W.value q ω) ∂P) =
      (∫ ω, X ω * Y ω ∂P) * rectangleCovariance r q := by
  have ordered (a b : Rectangle) (hab : a.start ≤ b.start) {U V : Ω → ℝ}
      (hU : Measurable[F.filtration a.start] U) (hV : Measurable[F.filtration b.start] V)
      (hULp : MemLp U 2 P) (hVLp : MemLp V 2 P) :
      (∫ ω, (U ω * W.value a ω) * (V ω * W.value b ω) ∂P) =
        (∫ ω, U ω * V ω ∂P) * rectangleCovariance a b := by
    by_cases hdisjoint : a.stop ≤ b.start
    · have hzero : rectangleCovariance a b = 0 := by
        rw [rectangleCovariance_eq, max_eq_right hab,
          max_eq_right (sub_nonpos.mpr ((min_le_left _ _).trans hdisjoint)), zero_mul]
      rw [hzero, mul_zero]
      exact W.integral_mul_disjoint_time a b hdisjoint hU hV
    · have hstop := (le_of_lt (lt_of_not_ge hdisjoint) : b.start ≤ a.stop)
      let a₁ : Rectangle := { a with stop := b.start, start_le_stop := hab }
      let a₂ : Rectangle := { a with
        start := b.start
        nonneg_start := b.nonneg_start
        start_le_stop := hstop }
      have hU' : Measurable[F.filtration b.start] U := hU.mono (F.filtration.mono hab) le_rfl
      have hcov : rectangleCovariance a₂ b = rectangleCovariance a b := by
        simp [rectangleCovariance_eq, a₂, max_eq_right hab]
      have hsplit :
          (∫ ω, (U ω * W.value a ω) * (V ω * W.value b ω) ∂P) =
            ∫ ω, (U ω * W.value a₁ ω) * (V ω * W.value b ω)
              + (U ω * W.value a₂ ω) * (V ω * W.value b ω) ∂P := by
        apply integral_congr_ae
        filter_upwards [W.value_split_time_ae a b.start hab hstop] with ω hω
        change W.value a ω = W.value a₁ ω + W.value a₂ ω at hω
        rw [hω, mul_add, add_mul]
      have hVLp' := W.memLp_mul_value_of_past b hV hVLp
      have h₁ : Integrable (fun ω => (U ω * W.value a₁ ω) * (V ω * W.value b ω)) P :=
        (W.memLp_mul_value_of_past a₁ hU hULp).integrable_mul hVLp'
      have h₂ : Integrable (fun ω => (U ω * W.value a₂ ω) * (V ω * W.value b ω)) P :=
        (W.memLp_mul_value_of_past a₂ hU' hULp).integrable_mul hVLp'
      rw [hsplit, integral_add h₁ h₂, W.integral_mul_disjoint_time a₁ b le_rfl hU hV,
        zero_add, W.integral_mul_same_start a₂ b rfl hU' hV, hcov]
  rcases le_total r.start q.start with h | h
  · exact ordered r q h hX hY hXLp hYLp
  · have hcov : rectangleCovariance q r = rectangleCovariance r q := by
      unfold rectangleCovariance
      rw [inter_comm]
    simpa only [mul_comm (Y _) (X _),
      mul_comm (Y _ * W.value q _) (X _ * W.value r _), hcov] using
      ordered q r h hY hX hYLp hXLp

/-- Every elementary predictable rectangle gives an admissible Walsh integrand. -/
noncomputable def PredictableL2.elementary [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (r : Rectangle) (A : Set Ω)
    (hA : MeasurableSet[F.filtration r.start] A) : PredictableL2 F where
  val := (A ×ˢ r.region).indicator (fun _ => 1)
  predictable := by
    have hE : MeasurableSet[F.predictable] (A ×ˢ r.region) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨r, A, hA, rfl⟩)
    exact measurable_const.indicator hE
  squareIntegrable := by
    apply memLp_indicator_const 2 ((F.filtration.le _ _ hA).prod r.measurableSet_region)
    apply Or.inr
    rw [noiseProductMeasure, Measure.prod_prod]
    exact (ENNReal.mul_lt_top (measure_lt_top P A) r.intensity_region_lt_top).ne

theorem WalshIntegral.integral_elementary [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
    {W : WhiteNoise F} (I : WalshIntegral W) (r : Rectangle) (A : Set Ω)
    (hA : MeasurableSet[F.filtration r.start] A) :
    (I.integral (PredictableL2.elementary r A hA) : Ω → ℝ) =ᵐ[P]
      A.indicator (W.value r) :=
  I.elementary r A _ hA Filter.EventuallyEq.rfl

end SBM
