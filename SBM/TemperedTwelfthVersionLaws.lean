import SBM.TemperedTwelfthLawTightness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SBM

private theorem measurable_temperedEval_at [MeasurableSpace TemperedPathSpace]
    [OpensMeasurableSpace TemperedPathSpace] (z : TemperedSurfaceDomain) :
    Measurable (fun u : TemperedPathSpace ↦ u.eval z) :=
  (TemperedPathSpace.continuous_eval z).measurable

/-- A path-valued version need only agree on a dense family of observations.
Continuity in $L^2$ identifies it at every fixed nonnegative time and
space point through uniqueness of the limit in measure. -/
theorem ae_eq_temperedEval_of_dense_l2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]
    {d : ℕ → TemperedSurfaceDomain} (hd : DenseRange d)
    {X : TemperedSurfaceDomain → Lp ℝ 2 P} (hX : Continuous X)
    {Z : Ω → TemperedPathSpace} (hZ : Measurable Z)
    (hversion : ∀ n, (fun ω ↦ (Z ω).eval (d n)) =ᵐ[P] (X (d n) : Ω → ℝ))
    (z : TemperedSurfaceDomain) :
    (fun ω ↦ (Z ω).eval z) =ᵐ[P] (X z : Ω → ℝ) := by
  choose k hk using fun n : ℕ ↦ hd.exists_dist_lt z (Nat.one_div_pos_of_nat (n := n))
  have hdz : Tendsto (fun n ↦ d (k n)) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (dist_comm z (d (k n)) ▸ hk n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hmod : TendstoInMeasure P (fun n ω ↦ (Z ω).eval (d (k n))) atTop
      (fun ω ↦ (Z ω).eval z) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact ((measurable_temperedEval_at (d (k n))).comp hZ).aestronglyMeasurable
    · exact ae_of_all P fun ω ↦ ((Z ω).toSurface.continuous.tendsto z).comp hdz
  have hobs := tendstoInMeasure_of_tendsto_Lp (hX.continuousAt.tendsto.comp hdz)
  exact tendstoInMeasure_ae_unique hmod
    (hobs.congr_left fun n ↦ (hversion (k n)).symm)

/-- The anisotropic twelfth-order bounds imply continuity of the
underlying observations in the $L^2$ norm. -/
theorem continuous_l2_of_temperedTwelfthIncrements {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : TemperedSurfaceDomain → Lp ℝ 2 P)
    (hinc : ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (z q : TemperedSurfaceDomain), (z.1 : ℝ) ≤ N → (q.1 : ℝ) ≤ N →
        eLpNorm ((X z : Ω → ℝ) - (X q : Ω → ℝ)) 12 P ^ 2 ≤
          ENNReal.ofReal (K * (|z.2 - q.2| + Real.sqrt |(z.1 : ℝ) - q.1|))) :
    Continuous X := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨N, hN⟩ := exists_nat_gt (z.1 : ℝ)
  obtain ⟨K, hK, hKbound⟩ := hinc N
  have hcont : Continuous (fun q : TemperedSurfaceDomain ↦ dist q z) := continuous_id.dist continuous_const
  have hzlim : Tendsto (fun q ↦ dist q z) (𝓝 z) (𝓝 0) := by
    simpa only [dist_self] using hcont.tendsto z
  have hbnd : Tendsto (fun q ↦ Real.sqrt (K * (dist q z + Real.sqrt (dist q z)))) (𝓝 z) (𝓝 0) := by
    have hInner := hzlim.add ((Real.continuous_sqrt.tendsto 0).comp hzlim)
    simpa only [Real.sqrt_zero, add_zero, mul_zero] using
      (Real.continuous_sqrt.tendsto (K * (0 + Real.sqrt 0))).comp (hInner.const_mul K)
  have hhorizon : ∀ᶠ q in 𝓝 z, (q.1 : ℝ) < N :=
    ((continuous_subtype_val.comp continuous_fst).continuousAt : ContinuousAt
      (fun q : TemperedSurfaceDomain ↦ (q.1 : ℝ)) z).eventually (gt_mem_nhds hN)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbnd
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [hhorizon] with q hq
  have ht : |(q.1 : ℝ) - z.1| ≤ dist q z := by
    rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hx : |q.2 - z.2| ≤ dist q z := by
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_right _ _
  have h := (hKbound q z hq.le hN.le).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add hx (Real.sqrt_le_sqrt ht)) hK))
  have hm : AEStronglyMeasurable ((X q : Ω → ℝ) - (X z : Ω → ℝ)) P :=
    (Lp.aestronglyMeasurable (X q)).sub (Lp.aestronglyMeasurable (X z))
  have hlp := (pow_le_pow_left'
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 12) hm) 2).trans h
  have hdist : ENNReal.ofReal (dist (X q) (X z)) =
      eLpNorm ((X q : Ω → ℝ) - (X z : Ω → ℝ)) 2 P := by
    rw [dist_eq_norm, ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
  rw [← hdist, ← ENNReal.ofReal_pow dist_nonneg] at hlp
  exact Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlp)

/-- Uniform squared $L^{12}$ bounds of the observations on their original
probability spaces transfer to the path laws of measurable versions.
The sample spaces may depend on the approximation index. -/
theorem temperedTwelfthRectangleNormBounds_of_l2_versions
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]
    {X : ∀ i, TemperedSurfaceDomain → Lp ℝ 2 (P i)}
    {Z : ∀ i, Ω i → TemperedPathSpace} (hZ : ∀ i, Measurable (Z i))
    {d : ℕ → TemperedSurfaceDomain} (hd : DenseRange d)
    (hversion : ∀ i n, (fun ω ↦ (Z i ω).eval (d n)) =ᵐ[P i] (X i (d n) : Ω i → ℝ))
    (hNorm : ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      (∀ i (z : TemperedSurfaceDomain), (z.1 : ℝ) ≤ N →
        eLpNorm (X i z : Ω i → ℝ) 12 (P i) ^ 2 ≤ ENNReal.ofReal K) ∧
      (∀ i (z q : TemperedSurfaceDomain), (z.1 : ℝ) ≤ N → (q.1 : ℝ) ≤ N →
        eLpNorm ((X i z : Ω i → ℝ) - (X i q : Ω i → ℝ)) 12 (P i) ^ 2 ≤
          ENNReal.ofReal (K * (|z.2 - q.2| + Real.sqrt |(z.1 : ℝ) - q.1|)))) :
    TemperedTwelfthRectangleNormBounds (fun i ↦ (P i).map (Z i)) := by
  have hX (i : ι) : Continuous (X i) := by
    apply continuous_l2_of_temperedTwelfthIncrements
    intro N
    obtain ⟨K, hK, _, hinc⟩ := hNorm N
    exact ⟨K, hK, hinc i⟩
  intro N
  obtain ⟨K, hK, hpoint, hinc⟩ := hNorm N
  have hAE (i : ι) (z : TemperedSurfaceDomain) :
      (fun ω ↦ (Z i ω).eval z) =ᵐ[P i] (X i z : Ω i → ℝ) :=
    ae_eq_temperedEval_of_dense_l2 hd (hX i) (hZ i) (hversion i) z
  have he (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (u : TemperedPathSpace) :
      u.testedValue t x = u.eval (⟨t, ht⟩, x) :=
    u.toSurface.asPath_of_nonneg ht x
  refine ⟨K, hK, ?_, ?_⟩
  · intro i t ht x
    let z : TemperedSurfaceDomain := (⟨t, ht.1⟩, x)
    simp_rw [he t ht.1 x]
    change eLpNorm (fun u : TemperedPathSpace ↦ u.eval z) 12 ((P i).map (Z i)) ^ 2 ≤ _
    rw [eLpNorm_map_measure (measurable_temperedEval_at z).aestronglyMeasurable (hZ i).aemeasurable]
    have hm : (fun u : TemperedPathSpace ↦ u.eval z) ∘ Z i =ᵐ[P i] (X i z : Ω i → ℝ) := hAE i z
    rw [eLpNorm_congr_ae hm]
    exact hpoint i z ht.2
  · intro i t ht s hs x y
    let z : TemperedSurfaceDomain := (⟨t, ht.1⟩, x)
    let q : TemperedSurfaceDomain := (⟨s, hs.1⟩, y)
    simp_rw [he t ht.1 x, he s hs.1 y]
    change eLpNorm (fun u : TemperedPathSpace ↦ u.eval z - u.eval q) 12 ((P i).map (Z i)) ^ 2 ≤ _
    have hm : Measurable (fun u : TemperedPathSpace ↦ u.eval z - u.eval q) :=
      (measurable_temperedEval_at z).sub (measurable_temperedEval_at q)
    rw [eLpNorm_map_measure hm.aestronglyMeasurable (hZ i).aemeasurable]
    have hm' : (fun u : TemperedPathSpace ↦ u.eval z - u.eval q) ∘ Z i =ᵐ[P i]
        ((X i z : Ω i → ℝ) - (X i q : Ω i → ℝ)) := (hAE i z).sub (hAE i q)
    rw [eLpNorm_congr_ae hm']
    exact hinc i z q ht.2 hs.2

end SBM
