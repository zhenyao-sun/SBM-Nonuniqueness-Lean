import SBM.RandomSourceBumpLaw
import SBM.SourceBumpTranslation
import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open SBM.SelectionSourceBudget

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

private theorem WhiteNoise.dist_sq_walshIntegral (W : WhiteNoise F) (g h : PredictableL2 F) :
    dist (W.walshIntegral.integral g) (W.walshIntegral.integral h) ^ 2 =
      ∫ z, (g.val z - h.val z) ^ 2 ∂noiseProductMeasure P := by
  let f : PredictableL2 F := ⟨g.val - h.val, g.predictable.sub h.predictable,
    g.squareIntegrable.sub h.squareIntegrable⟩
  have hlin : W.walshIntegral.integral f = W.walshIntegral.integral g - W.walshIntegral.integral h := by
    simpa [sub_eq_add_neg] using W.walshIntegral.linear 1 (-1) g h f
      (ae_of_all _ fun z => by simp [f, sub_eq_add_neg])
  change _ = ∫ z, f.val z ^ 2 ∂noiseProductMeasure P
  rw [dist_sq_L2_eq_integral, ← W.integral_sq_walshIntegral f]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (W.walshIntegral.integral g) (W.walshIntegral.integral h)] with ω hω
  rw [hlin, hω]
  rfl

private theorem WhiteNoise.dist_sq_startMeasurableBump_le (W : WhiteNoise F)
    {s t m R δ : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hm : 0 < m) (hR : 0 ≤ R)
    {X Y : Ω → ℝ} (hX : Measurable[F.filtration s] X) (hY : Measurable[F.filtration s] Y)
    {w : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L w)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hδ : δ ≤ 1) (hXY : ∀ ω, |X ω - Y ω| ≤ δ) :
    let g := PredictableL2.ofStartMeasurableBump hs hst hm hX hL.continuous.measurable hunit
    let g' := PredictableL2.ofStartMeasurableBump hs hst hm hY hL.continuous.measurable hunit
    dist (W.walshIntegral.integral g) (W.walshIntegral.integral g') ^ 2 ≤
      (t - s) * (2 * (1 + Real.sqrt m * R)) *
        ((m ^ (-(1 / 4 : ℝ)) * L / Real.sqrt m) * δ) ^ 2 := by
  intro g g'
  let A := 2 * (1 + Real.sqrt m * R)
  let C := m ^ (-(1 / 4 : ℝ)) * (L : ℝ) / Real.sqrt m
  have hA : 0 ≤ A := by positivity
  have hC : 0 ≤ C := by positivity
  let v (z : Ω × SpaceTime) := (g.val z - g'.val z) ^ 2
  have hi : Integrable v (P.prod intensity) :=
    (g.squareIntegrable.sub g'.squareIntegrable).integrable_sq
  rw [W.dist_sq_walshIntegral]
  change (∫ z, v z ∂(P.prod intensity)) ≤ _
  rw [integral_prod _ hi]
  have hLE (ω : Ω) : (∫ p, v (ω, p) ∂intensity) ≤ (t - s) * A * (C * δ) ^ 2 := by
    let b := fun y => sourceBump m (X ω) w y - sourceBump m (Y ω) w y
    have hpoint (p : SpaceTime) : v (ω, p) = spatialWeightIntegrand b s t p ^ 2 := by
      change (spatialWeightIntegrand (sourceBump m (X ω) w) s t p -
        spatialWeightIntegrand (sourceBump m (Y ω) w) s t p) ^ 2 = _
      by_cases hp : p.1 ∈ Ioc s t <;> simp [spatialWeightIntegrand, b, hp]
    simp_rw [hpoint]
    rw [integral_sq_spatialWeightIntegrand hs hst]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hst)
    refine (integral_sq_sourceBump_sub_le hm hR hL hw₀ hunit ((hXY ω).trans hδ)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hXY ω) hC) 2) hA
  have hInt := integral_mono hi.integral_prod_left (integrable_const _) hLE
  simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hInt

private theorem floor_center_error (x : ℝ) (n : ℕ) :
    |(⌊((n : ℝ) + 1) * x⌋ : ℝ) / ((n : ℝ) + 1) - x| ≤ ((n : ℝ) + 1)⁻¹ := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hle : (⌊((n : ℝ) + 1) * x⌋ : ℝ) / ((n : ℝ) + 1) ≤ x := (div_le_iff₀ hp).mpr (by
    exact (Int.floor_le (((n : ℝ) + 1) * x)).trans_eq (mul_comm _ _))
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  have hh := Int.lt_floor_add_one (((n : ℝ) + 1) * x)
  have he : x - (⌊((n : ℝ) + 1) * x⌋ : ℝ) / ((n : ℝ) + 1) =
      (((n : ℝ) + 1) * x - (⌊((n : ℝ) + 1) * x⌋ : ℝ)) / ((n : ℝ) + 1) := by
    field_simp
  rw [neg_sub, he, ← one_div]
  exact (div_le_div_iff_of_pos_right hp).mpr (by linarith)

set_option maxHeartbeats 900000 in
/-- A compact Lipschitz source bump with any start-measurable real
center has Gaussian Walsh integral independent of the past. -/
theorem WhiteNoise.startMeasurableSourceBump_law_indep (W : WhiteNoise F)
    {s t m R : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hm : 0 < m) (hR : 0 ≤ R)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X)
    {w : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L w)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1) :
    let g := PredictableL2.ofStartMeasurableBump hs hst hm hX hL.continuous.measurable hunit
    let I : Ω → ℝ := W.walshIntegral.integral g
    HasLaw I (gaussianReal 0 (t - s).toNNReal) P ∧ Indep ((borel ℝ).comap I) (F.filtration s) P := by
  intro g I
  let k (n : ℕ) : ℝ := (n : ℝ) + 1
  let A (n : ℕ) (ω : Ω) := ⌊k n * X ω⌋
  let c (n : ℕ) (z : ℤ) := (z : ℝ) / k n
  let Xn (n : ℕ) := c n ∘ A n
  have hA (n : ℕ) : Measurable[F.filtration s] (A n) :=
    Int.measurable_floor.comp (hX.const_mul _)
  have hc (n : ℕ) : Measurable (c n) := measurable_of_countable _
  have hXn (n : ℕ) : Measurable[F.filtration s] (Xn n) := (hc n).comp (hA n)
  let gn (n : ℕ) := PredictableL2.ofStartMeasurableBump hs hst hm (hXn n)
    hL.continuous.measurable hunit
  let In (n : ℕ) := W.walshIntegral.integral (gn n)
  let Z := W.walshIntegral.integral g
  have hStep (n : ℕ) := W.countableSourceBump_law_indep hs hst hm
    (c n) (hc n) (hA n) hL.continuous.measurable hunit
  have hk (n : ℕ) : 1 ≤ k n := by simp [k]
  have hδ (n : ℕ) : (k n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hk n)
  have hXY (n : ℕ) (ω : Ω) : |Xn n ω - X ω| ≤ (k n)⁻¹ := floor_center_error (X ω) n
  let K := (t - s) * (2 * (1 + Real.sqrt m * R)) *
    (m ^ (-(1 / 4 : ℝ)) * (L : ℝ) / Real.sqrt m) ^ 2
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hst) (by positivity)) (sq_nonneg _)
  have hbound (n : ℕ) : dist (In n) Z ≤ Real.sqrt K * (k n)⁻¹ := by
    have h := W.dist_sq_startMeasurableBump_le hs hst hm hR (hXn n) hX hL hw₀ hunit (hδ n) (hXY n)
    have h' : dist (In n) Z ^ 2 ≤ (Real.sqrt K * (k n)⁻¹) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK]
      simpa only [K, mul_assoc, mul_pow] using h
    have hpos : 0 ≤ Real.sqrt K * (k n)⁻¹ :=
      mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (zero_le_one.trans (hk n)))
    simpa only [Real.sqrt_sq hpos] using Real.le_sqrt_of_sq_le h'
  have hinv : Tendsto (fun n => (k n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ k n by
        exact le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have hlimit : Tendsto In atTop (𝓝 Z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) hbound
      (by simpa only [mul_zero] using hinv.const_mul (Real.sqrt K))
  exact gaussian_law_indep_of_tendsto_L2 (F := F) (sub_nonneg.mpr hst)
    hlimit (fun n => (hStep n).1) (fun n => (hStep n).2)

end SBM
