import SBM.SelectionLatticeScalarIto
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter Set MeasureTheory Function

namespace SBM

/-- A smooth extension of the Laplace test with globally bounded slope.
On nonnegative pairings the test and both derivatives agree with the exponential. -/
noncomputable def weightedLaplaceTest (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.exp (-x) else Real.exp x - 2 * x

noncomputable def weightedLaplaceSlope (x : ℝ) : ℝ :=
  if 0 ≤ x then -Real.exp (-x) else Real.exp x - 2

noncomputable def weightedLaplaceCurvature (x : ℝ) : ℝ :=
  Real.exp (-|x|)

private theorem hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
  simpa only [Function.comp_apply, id_eq, mul_neg, mul_one] using
    (Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg)

private theorem ici_union_iic_zero : Ici (0 : ℝ) ∪ Iic 0 = univ := by
  ext x
  simp only [mem_union, mem_Ici, mem_Iic, mem_univ, iff_true]
  exact le_total 0 x

theorem hasDerivAt_weightedLaplaceTest (x : ℝ) :
    HasDerivAt weightedLaplaceTest (weightedLaplaceSlope x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [weightedLaplaceSlope, if_neg hx.not_ge]
    have h := (Real.hasDerivAt_exp x).sub ((hasDerivAt_id x).const_mul 2)
    rw [mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [weightedLaplaceTest, not_le.mpr hy]
  · have hp : HasDerivWithinAt weightedLaplaceTest (-1) (Ici 0) 0 := by
      have h := (hasDerivAt_exp_neg 0).hasDerivWithinAt (s := Ici 0)
      rw [neg_zero, Real.exp_zero] at h
      refine h.congr ?_ ?_
      · intro x hx
        simp [weightedLaplaceTest, show 0 ≤ x from hx]
      · simp [weightedLaplaceTest]
    have hn : HasDerivWithinAt weightedLaplaceTest (-1) (Iic 0) 0 := by
      have h := ((Real.hasDerivAt_exp 0).sub ((hasDerivAt_id (0 : ℝ)).const_mul 2)).hasDerivWithinAt (s := Iic 0)
      have he : Real.exp (0 : ℝ) - 2 * 1 = -1 := by norm_num
      rw [he] at h
      refine h.congr ?_ ?_
      · intro x hx
        rcases (show x ≤ 0 from hx).eq_or_lt with rfl | hx
        · simp [weightedLaplaceTest]
        · simp [weightedLaplaceTest, not_le.mpr hx]
      · simp [weightedLaplaceTest]
    have h := hp.union hn
    rw [ici_union_iic_zero, hasDerivWithinAt_univ] at h
    simpa [weightedLaplaceSlope] using h
  · rw [weightedLaplaceSlope, if_pos hx.le]
    apply (hasDerivAt_exp_neg x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [weightedLaplaceTest, show 0 ≤ y from hy.le]

theorem hasDerivAt_weightedLaplaceSlope (x : ℝ) :
    HasDerivAt weightedLaplaceSlope (weightedLaplaceCurvature x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [weightedLaplaceCurvature, abs_of_neg hx, neg_neg]
    apply ((Real.hasDerivAt_exp x).sub_const 2).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [weightedLaplaceSlope, not_le.mpr hy]
  · have hp : HasDerivWithinAt weightedLaplaceSlope 1 (Ici 0) 0 := by
      have h := (hasDerivAt_exp_neg 0).neg.hasDerivWithinAt (s := Ici 0)
      have he : -(-Real.exp (-(0 : ℝ))) = 1 := by simp
      rw [he] at h
      refine h.congr ?_ ?_
      · intro x hx
        simp [weightedLaplaceSlope, show 0 ≤ x from hx]
      · simp [weightedLaplaceSlope]
    have hn : HasDerivWithinAt weightedLaplaceSlope 1 (Iic 0) 0 := by
      have h := ((Real.hasDerivAt_exp 0).sub_const 2).hasDerivWithinAt (s := Iic 0)
      rw [Real.exp_zero] at h
      refine h.congr ?_ ?_
      · intro x hx
        rcases (show x ≤ 0 from hx).eq_or_lt with rfl | hx
        · norm_num [weightedLaplaceSlope]
        · simp [weightedLaplaceSlope, not_le.mpr hx]
      · norm_num [weightedLaplaceSlope]
    have h := hp.union hn
    rw [ici_union_iic_zero, hasDerivWithinAt_univ] at h
    simpa [weightedLaplaceCurvature] using h
  · rw [weightedLaplaceCurvature, abs_of_pos hx]
    have h := (hasDerivAt_exp_neg x).neg
    rw [neg_neg] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [weightedLaplaceSlope, show 0 ≤ y from hy.le]

theorem abs_weightedLaplaceSlope_le (x : ℝ) : |weightedLaplaceSlope x| ≤ 2 := by
  by_cases hx : 0 ≤ x
  · rw [weightedLaplaceSlope, if_pos hx, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))).trans (by norm_num)
  · rw [weightedLaplaceSlope, if_neg hx, abs_le]
    have he := Real.exp_le_one_iff.mpr (lt_of_not_ge hx).le
    constructor <;> linarith [Real.exp_pos x]

theorem abs_weightedLaplaceCurvature_le (x : ℝ) : |weightedLaplaceCurvature x| ≤ 1 := by
  rw [weightedLaplaceCurvature, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))

theorem abs_weightedLaplaceCurvature_sub_le (x y : ℝ) :
    |weightedLaplaceCurvature x - weightedLaplaceCurvature y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Iic (0 : ℝ))
    (fun r _ => (Real.hasDerivAt_exp r).hasDerivWithinAt)
    (fun r hr => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr hr)
    (convex_Iic _) (neg_nonpos.mpr (abs_nonneg y)) (neg_nonpos.mpr (abs_nonneg x))
  simp only [Real.norm_eq_abs, one_mul, neg_sub_neg] at h
  refine h.trans (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [abs_sub_abs_le_abs_sub x y]
  · simpa only [abs_sub_comm y x] using abs_sub_abs_le_abs_sub y x

open SBM.SelectionLatticeScalarGrid SBM.SelectionLatticeNegativePart

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : Filtration ℝ mΩ}

/-- The expected exponential Itô identity for a nonnegative scalar pairing,
obtained from the bounded-slope extension and the continuous envelope. -/
theorem expected_exp_neg_ito
    {T K₀ : ℝ} (hT : 0 ≤ T) (hK₀ : 0 ≤ K₀)
    (X M A E b a : ℝ → Ω → ℝ)
    (hX : Adapted F X) (hE : Adapted F E) (hM : Martingale M F P)
    (hA : Martingale (fun t ω => M t ω ^ 2 - A t ω) F P)
    (hXc : ∀ ω, Continuous (fun t => X t ω))
    (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hAc : ∀ ω, Continuous (fun t => A t ω))
    (hEc : ∀ ω, Continuous (fun t => E t ω))
    (h₀ : ∀ ω, M 0 ω = 0 ∧ |X 0 ω| ≤ K₀ ∧ E 0 ω ≤ K₀)
    (hb : Measurable (uncurry b)) (ha : Measurable (uncurry a))
    (hbI : Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (haI : Integrable (fun z : Ω × ℝ => a z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hcap : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc 0 T), |b r ω| ≤ E r ω ∧ a r ω ∈ Icc 0 (E r ω))
    (hI : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
      X t ω = X 0 ω + M t ω + (∫ r in Ioc 0 t, b r ω) ∧ A t ω = ∫ r in Ioc 0 t, a r ω)
    (hX₀ : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, 0 ≤ X t ω) :
    (∫ ω, Real.exp (-X T ω) ∂P) = (∫ ω, Real.exp (-X 0 ω) ∂P) +
      ∫ r in Ioc 0 T, ∫ ω, Real.exp (-X r ω) * (a r ω / 2 - b r ω) ∂P := by
  let test (x : ℝ) := weightedLaplaceTest x / 2
  let slope (x : ℝ) := weightedLaplaceSlope x / 2
  let curv (x : ℝ) := weightedLaplaceCurvature x / 2
  have hTest (x : ℝ) : HasDerivAt test (slope x) x := (hasDerivAt_weightedLaplaceTest x).div_const _
  have hDer (x : ℝ) : HasDerivAt slope (curv x) x := (hasDerivAt_weightedLaplaceSlope x).div_const _
  have hTm : Measurable test := (continuous_iff_continuousAt.mpr fun x => (hTest x).continuousAt).measurable
  have hSm : Continuous slope := continuous_iff_continuousAt.mpr fun x => (hDer x).continuousAt
  have hCm : Continuous curv := (Real.continuous_exp.comp continuous_abs.neg).div_const _
  have hSL (x : ℝ) : |slope x| ≤ 1 := by
    unfold slope
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num : (0 : ℝ) < 2)]
    exact abs_weightedLaplaceSlope_le x
  have hCL (x : ℝ) : |curv x| ≤ 1 / 2 := by
    unfold curv
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_weightedLaplaceCurvature_le x) (by norm_num)
  have hCurvLip (x y : ℝ) : |curv y - curv x| ≤ 1 / 2 * |y - x| := by
    unfold curv
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_right (abs_weightedLaplaceCurvature_sub_le y x) (by norm_num)).trans_eq (by ring)
  have hLip (x y : ℝ) : |test x - test y| ≤ |x - y| := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := (univ : Set ℝ))
      (fun r _ => (hTest r).hasDerivWithinAt)
      (fun r _ => by simpa only [Real.norm_eq_abs] using hSL r)
      convex_univ (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs, one_mul] using H
  have hFormula := expected_test_ito (P := P) (F := F) hT test slope curv hTm hSm hCm hLip hSL hCL
    (by norm_num) (by norm_num)
    (abs_scalar_compensated_step_le (by norm_num) hTest hDer hCL hCurvLip)
    hK₀ X M A E b a hX hE hM hA hXc hMc hAc hEc h₀ hb ha hbI haI hcap hI
  have hExp (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ ω, test (X t ω) ∂P) = (∫ ω, Real.exp (-X t ω) ∂P) / 2 := by
    rw [← integral_div]
    exact integral_congr_ae ((hX₀ t ht).mono fun ω hω => by simp [test, weightedLaplaceTest, hω])
  have hRate : (∫ r in Ioc 0 T, ∫ ω, slope (X r ω) * b r ω + curv (X r ω) * a r ω / 2 ∂P) =
      (∫ r in Ioc 0 T, ∫ ω, Real.exp (-X r ω) * (a r ω / 2 - b r ω) ∂P) / 2 := by
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with r hr
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [hX₀ r (Ioc_subset_Icc_self hr)] with ω hω
    simp only [slope, curv, weightedLaplaceSlope, weightedLaplaceCurvature, if_pos hω, abs_of_nonneg hω]
    ring
  rw [hExp T ⟨hT, le_rfl⟩, hExp 0 ⟨le_rfl, hT⟩, hRate] at hFormula
  linarith

end SBM
