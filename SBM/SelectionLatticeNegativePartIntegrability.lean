import SBM.SelectionLatticeNegativePartExpectation

namespace SBM.SelectionLatticeNegativePart

open MeasureTheory Set Filter

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [MeasurableSpace Ω] in
private theorem abs_smoothTestRate_le {ε a L Q : ℝ} (hε : 0 < ε)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (d q σ : ℤ → ℝ → Ω → ℝ)
    (i : ℤ) (s : ℝ) (ω : Ω) (hq : |q i s ω| ≤ Q)
    (hσ : |σ i s ω| ≤ L * |d i s ω|) :
    |smoothTestRate ε a d q σ i s ω| ≤
      a * (|d (i - 1) s ω| + |d (i + 1) s ω| + 2 * |d i s ω|) + Q + L ^ 2 * ε / 4 := by
  let x := d i s ω
  let y := d (i - 1) s ω
  let z := d (i + 1) s ω
  have h := smoothSlope_bounds hε x
  have hp : |smoothSlope ε x| ≤ 1 := by rw [abs_of_nonpos h.2]; linarith only [h.1]
  have hd : |a * (y + z - 2 * x) + q i s ω| ≤ a * (|y| + |z| + 2 * |x|) + Q := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hq)
    rw [abs_mul, abs_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hc := smoothCurvature_mul_sq_le hε hL hσ
  calc
    _ ≤ |smoothSlope ε x * (a * (y + z - 2 * x) + q i s ω)| +
        |smoothCurvature ε x * (σ i s ω) ^ 2 / 2| := abs_add_le _ _
    _ ≤ a * (|y| + |z| + 2 * |x|) + Q + L ^ 2 * ε / 4 := by
      apply add_le_add
      · rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans (by simpa only [one_mul] using hd)
      · rw [abs_of_nonneg (div_nonneg
          (mul_nonneg (smoothCurvature_nonneg _ _) (sq_nonneg _)) (by norm_num))]
        linarith only [hc]

/-- Uniform first moments, a bounded source gap and the diagonal Lipschitz
bound suffice for all integrability obligations of the smooth comparison test. -/
theorem integrable_smoothTestRate {T a L C Q ε : ℝ} (hε : 0 < ε)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (d q σ : ℤ → ℝ → Ω → ℝ)
    (hd : ∀ i, Measurable (Function.uncurry (d i)))
    (hqM : ∀ i, Measurable (Function.uncurry (q i)))
    (hσM : ∀ i, Measurable (Function.uncurry (σ i)))
    (hm : ∀ i t, t ∈ Icc 0 T → Integrable (d i t) P ∧ (∫ ω, |d i t ω| ∂P) ≤ C)
    (hq : ∀ i s, s ∈ Icc 0 T → ∀ᵐ ω ∂P, |q i s ω| ≤ Q)
    (hσ : ∀ i s, s ∈ Icc 0 T → ∀ᵐ ω ∂P, |σ i s ω| ≤ L * |d i s ω|)
    (i : ℤ) :
    (∀ s ∈ Icc 0 T, Integrable (smoothTestRate ε a d q σ i s) P) ∧
      IntegrableOn (fun s => ∫ ω, smoothTestRate ε a d q σ i s ω ∂P) (Ioc 0 T) := by
  have hSlope : Continuous (smoothSlope ε) := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_smoothSlope hε x).continuousAt)
  have hCurv : Measurable (smoothCurvature ε) := by
    unfold smoothCurvature smoothRadius
    fun_prop
  have hR : Measurable (Function.uncurry (smoothTestRate ε a d q σ i)) := by
    have hD : Measurable (Function.uncurry (d (i - 1))) := hd _
    have hE : Measurable (Function.uncurry (d (i + 1))) := hd _
    exact ((hSlope.measurable.comp (hd i)).mul
      ((((hD.add hE).sub ((hd i).const_mul 2)).const_mul a).add (hqM i))).add
      (((hCurv.comp (hd i)).mul ((hσM i).pow_const 2)).div_const 2)
  let B (s : ℝ) (ω : Ω) :=
    a * (|d (i - 1) s ω| + |d (i + 1) s ω| + 2 * |d i s ω|) + Q + L ^ 2 * ε / 4
  have hB (s : ℝ) (hs : s ∈ Icc 0 T) : Integrable (B s) P :=
    (((((hm (i - 1) s hs).1.abs.add (hm (i + 1) s hs).1.abs).add
      ((hm i s hs).1.abs.const_mul 2)).const_mul a).add (integrable_const Q)).add
      (integrable_const _)
  have hDom (s : ℝ) (hs : s ∈ Icc 0 T) :
      ∀ᵐ ω ∂P, |smoothTestRate ε a d q σ i s ω| ≤ B s ω := by
    filter_upwards [hq i s hs, hσ i s hs] with ω hq' hσ'
    exact abs_smoothTestRate_le hε ha hL d q σ i s ω hq' hσ'
  have hI (s : ℝ) (hs : s ∈ Icc 0 T) : Integrable (smoothTestRate ε a d q σ i s) P := by
    have H := hR.comp (measurable_const.prodMk measurable_id : Measurable (fun ω : Ω => (s, ω)))
    exact (hB s hs).mono' H.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hDom s hs)
  refine ⟨hI, ?_⟩
  have hM : Measurable (fun s => ∫ ω, smoothTestRate ε a d q σ i s ω ∂P) :=
    (hR.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  refine (integrable_const (μ := volume.restrict (Ioc 0 T))
    (a * (4 * C) + Q + L ^ 2 * ε / 4)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' := Ioc_subset_Icc_self hs
  rw [Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs.trans
    (integral_mono_ae (hI s hs').abs (hB s hs') (hDom s hs'))).trans ?_
  let N (ω : Ω) := |d (i - 1) s ω| + |d (i + 1) s ω| + 2 * |d i s ω|
  have hleft := (hm (i - 1) s hs').1.abs
  have hright := (hm (i + 1) s hs').1.abs
  have hself := (hm i s hs').1.abs
  have hN : Integrable N P := (hleft.add hright).add (hself.const_mul 2)
  have hSum : (∫ ω, B s ω ∂P) =
      a * ((∫ ω, |d (i - 1) s ω| ∂P) + (∫ ω, |d (i + 1) s ω| ∂P) +
        2 * (∫ ω, |d i s ω| ∂P)) + Q + L ^ 2 * ε / 4 := by
    have H₁ : (∫ ω, B s ω ∂P) = (∫ ω, a * N ω + Q ∂P) + ∫ _ : Ω, L ^ 2 * ε / 4 ∂P :=
      integral_add ((hN.const_mul a).add (integrable_const Q)) (integrable_const _)
    have H₂ : (∫ ω, a * N ω + Q ∂P) = (∫ ω, a * N ω ∂P) + ∫ _ : Ω, Q ∂P :=
      integral_add (hN.const_mul a) (integrable_const Q)
    have H₃ : (∫ ω, N ω ∂P) =
        ((∫ ω, |d (i - 1) s ω| ∂P) + ∫ ω, |d (i + 1) s ω| ∂P) +
          ∫ ω, 2 * |d i s ω| ∂P := by
      exact (integral_add (hleft.add hright) (hself.const_mul 2)).trans
        (congrArg (· + (∫ ω, 2 * |d i s ω| ∂P)) (integral_add hleft hright))
    rw [H₁, H₂, integral_const_mul, H₃, integral_const_mul]
    simp only [integral_const, measureReal_univ_eq_one, one_smul]
  rw [hSum]
  gcongr
  linarith only [(hm (i - 1) s hs').2, (hm (i + 1) s hs').2, (hm i s hs').2]

end SBM.SelectionLatticeNegativePart
