import SBM.WhiteNoiseCoordinateContinuity
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace SBM

private theorem integrable_gaussianReal_pow (v : ℝ≥0) (n : ℕ) :
    Integrable (fun z => z ^ n) (gaussianReal 0 v) := by
  have hLp : MemLp id (n : ℝ≥0∞) (gaussianReal 0 v) := by
    simpa only [ENNReal.coe_natCast] using memLp_id_gaussianReal (μ := 0) (v := v) (n : ℝ≥0)
  apply (integrable_norm_iff (measurable_id.pow_const n).aestronglyMeasurable).mp
  simpa only [norm_pow, id_eq] using hLp.integrable_norm_pow'

private theorem integral_gaussianReal_cube_centered (v : ℝ≥0) :
    (∫ z, z ^ 3 ∂gaussianReal 0 v) = 0 := by
  have hi := integral_map (μ := gaussianReal 0 v)
    (measurable_id.neg.aemeasurable) (f := fun z : ℝ => z ^ 3)
    (measurable_id.pow_const 3).aestronglyMeasurable
  change (∫ z, z ^ 3 ∂(gaussianReal 0 v).map (fun z => -z)) =
    ∫ z, (-z) ^ 3 ∂gaussianReal 0 v at hi
  rw [gaussianReal_map_neg, neg_zero] at hi
  have heq (z : ℝ) : (-z) ^ 3 = -(z ^ 3) := by ring
  simp_rw [heq] at hi
  rw [integral_neg] at hi
  linarith

private theorem integral_gaussianReal_shift_fourth (a : ℝ) (v : ℝ≥0) :
    (∫ z, (a + z) ^ 4 ∂gaussianReal 0 v) = a ^ 4 + 6 * a ^ 2 * v + 3 * (v : ℝ) ^ 2 := by
  have h (z : ℝ) : (a + z) ^ 4 = (((a ^ 4 + (4 * a ^ 3) * z) + (6 * a ^ 2) * z ^ 2) +
      (4 * a) * z ^ 3) + z ^ 4 := by ring
  have h0 : Integrable (fun _ : ℝ => a ^ 4) (gaussianReal 0 v) := integrable_const _
  have h1 : Integrable (fun z : ℝ => (4 * a ^ 3) * z) (gaussianReal 0 v) := by
    simpa only [pow_one] using (integrable_gaussianReal_pow v 1).const_mul (4 * a ^ 3)
  have h2 := (integrable_gaussianReal_pow v 2).const_mul (6 * a ^ 2)
  have h3 := (integrable_gaussianReal_pow v 3).const_mul (4 * a)
  have h4 := integrable_gaussianReal_pow v 4
  have hvar : (∫ z, z ^ 2 ∂gaussianReal 0 v) = v := by
    have he := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at he
    simpa using he
  have h01 : Integrable (fun z : ℝ => a ^ 4 + 4 * a ^ 3 * z) (gaussianReal 0 v) := h0.add h1
  have h012 : Integrable (fun z : ℝ => a ^ 4 + 4 * a ^ 3 * z + 6 * a ^ 2 * z ^ 2)
      (gaussianReal 0 v) := h01.add h2
  have h0123 : Integrable (fun z : ℝ => a ^ 4 + 4 * a ^ 3 * z + 6 * a ^ 2 * z ^ 2 + 4 * a * z ^ 3)
      (gaussianReal 0 v) := h012.add h3
  simp_rw [h]
  rw [integral_add h0123 h4, integral_add h012 h3, integral_add h01 h2, integral_add h0 h1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, measureReal_univ_eq_one,
    integral_id_gaussianReal, hvar, integral_gaussianReal_cube_centered, integral_gaussian_fourth_centered]
  simp only [one_smul]
  ring

private theorem integrable_past_product_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X C : Ω → ℝ} (hmX : Measurable X) (hmC : Measurable C)
    (hX : Integrable (fun ω => X ω ^ 4) P) (hC : Integrable (fun ω => C ω ^ 4) P)
    {k l : ℕ} (hkl : k + l = 4) :
    Integrable (fun ω => X ω ^ k * C ω ^ l) P := by
  refine (hX.add hC).mono' (((hmX.pow_const k).mul (hmC.pow_const l)).aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  change |X ω| ^ k * |C ω| ^ l ≤ X ω ^ 4 + C ω ^ 4
  have abs4 (z : ℝ) : |z| ^ 4 = z ^ 4 := by
    calc
      _ = (|z| ^ 2) ^ 2 := by ring
      _ = _ := by rw [sq_abs]; ring
  rcases le_total |X ω| |C ω| with h | h
  · have he : |C ω| ^ k * |C ω| ^ l = C ω ^ 4 := by rw [← pow_add, hkl, abs4]
    rw [← he]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  · have he : |X ω| ^ k * |X ω| ^ l = X ω ^ 4 := by rw [← pow_add, hkl, abs4]
    rw [← he]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

/-- Every finite natural power of a white-noise rectangle increment is integrable. -/
theorem WhiteNoise.integrable_value_pow (W : WhiteNoise F) (r : Rectangle) (n : ℕ) :
    Integrable (fun ω => W.value r ω ^ n) P := by
  have hi := integrable_gaussianReal_pow (rectangleCovariance r r).toNNReal n
  rw [← W.map_value] at hi
  exact (integrable_map_measure (measurable_id.pow_const n).aestronglyMeasurable
    (W.measurable_value r).aemeasurable).mp hi

private theorem WhiteNoise.integral_value_pow_cube_eq_zero (W : WhiteNoise F) (r : Rectangle) :
    ∫ ω, W.value r ω ^ 3 ∂P = 0 := by
  rw [← integral_map (W.measurable_value r).aemeasurable
    (f := fun z : ℝ => z ^ 3) (measurable_id.pow_const 3).aestronglyMeasurable,
    W.map_value, integral_gaussianReal_cube_centered]

private theorem WhiteNoise.integral_value_pow_four (W : WhiteNoise F) (r : Rectangle) :
    ∫ ω, W.value r ω ^ 4 ∂P = 3 * (intensity r.region).toReal ^ 2 := by
  rw [← integral_map (W.measurable_value r).aemeasurable
    (f := fun z : ℝ => z ^ 4) (measurable_id.pow_const 4).aestronglyMeasurable,
    W.map_value, integral_gaussian_fourth_centered,
    Real.coe_toNNReal _ (by simp [rectangleCovariance])]
  simp [rectangleCovariance]

/-- Fourth-moment recursion across a future Gaussian rectangle with a
random coefficient already known at the rectangle's start. -/
theorem WhiteNoise.integral_fourth_add_past_mul_value (W : WhiteNoise F) (r : Rectangle)
    (X C : Ω → ℝ) (hmX : Measurable[F.filtration r.start] X)
    (hmC : Measurable[F.filtration r.start] C)
    (hX : Integrable (fun ω => X ω ^ 4) P) (hC : Integrable (fun ω => C ω ^ 4) P) :
    (∫ ω, (X ω + C ω * W.value r ω) ^ 4 ∂P) =
      (∫ ω, X ω ^ 4 ∂P) + 6 * (intensity r.region).toReal *
        (∫ ω, X ω ^ 2 * C ω ^ 2 ∂P) +
      3 * (intensity r.region).toReal ^ 2 * (∫ ω, C ω ^ 4 ∂P) := by
  let Z := W.value r
  let Y (k l : ℕ) (ω : Ω) := X ω ^ k * C ω ^ l * Z ω ^ l
  have hm (k l : ℕ) : Measurable[F.filtration r.start] (fun ω => X ω ^ k * C ω ^ l) :=
    (hmX.pow_const k).mul (hmC.pow_const l)
  have hind (k l : ℕ) : IndepFun (fun ω => X ω ^ k * C ω ^ l) (fun ω => Z ω ^ l) P :=
    (W.indepFun_of_past r (hm k l)).comp measurable_id (measurable_id.pow_const l)
  have hi (k l : ℕ) (hk : k + l = 4) : Integrable (Y k l) P :=
    (hind k l).integrable_mul
      (integrable_past_product_pow (hmX.mono (F.filtration.le _) le_rfl)
        (hmC.mono (F.filtration.le _) le_rfl) hX hC hk)
      (W.integrable_value_pow r l)
  have hsplit (k l : ℕ) : (∫ ω, Y k l ω ∂P) =
      (∫ ω, X ω ^ k * C ω ^ l ∂P) * ∫ ω, Z ω ^ l ∂P :=
    (hind k l).integral_fun_mul_eq_mul_integral ((hm k l).mono
      (F.filtration.le _) le_rfl).aestronglyMeasurable
      ((W.measurable_value r).pow_const l).aestronglyMeasurable
  have hpoint (ω : Ω) : (X ω + C ω * Z ω) ^ 4 =
     ((X ω ^ 4 + 4 * Y 3 1 ω) + 6 * Y 2 2 ω) + (4 * Y 1 3 ω + Y 0 4 ω) := by
    unfold Y
    ring
  change (∫ ω, (X ω + C ω * Z ω) ^ 4 ∂P) = _
  simp_rw [hpoint]
  have hsum₁ : Integrable (fun ω => (X ω ^ 4 + 4 * Y 3 1 ω) + 6 * Y 2 2 ω) P :=
    (hX.add ((hi 3 1 rfl).const_mul 4)).add ((hi 2 2 rfl).const_mul 6)
  have hsum₂ : Integrable (fun ω => 4 * Y 1 3 ω + Y 0 4 ω) P :=
    ((hi 1 3 rfl).const_mul 4).add (hi 0 4 rfl)
  have hsum₃ : Integrable (fun ω => X ω ^ 4 + 4 * Y 3 1 ω) P :=
    hX.add ((hi 3 1 rfl).const_mul 4)
  rw [integral_add hsum₁ hsum₂, integral_add hsum₃ ((hi 2 2 rfl).const_mul 6),
    integral_add hX ((hi 3 1 rfl).const_mul 4),
    integral_add ((hi 1 3 rfl).const_mul 4) (hi 0 4 rfl)]
  simp only [integral_const_mul, hsplit, Z, pow_one, W.integral_value, W.integral_value_pow_cube_eq_zero,
    W.integral_sq_value, W.integral_value_pow_four, mul_zero, add_zero, zero_add, pow_zero, one_mul]
  ring

/-- Deterministic rectangle energy at a given vector of coefficients. -/
noncomputable def rectangleVectorEnergy {n : ℕ} (R : Fin n → Rectangle) (a : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j)

set_option maxHeartbeats 800000 in
/-- The fourth-moment update for a whole finite future noise vector with
past-measurable random coefficients. Overlapping rectangles contribute
through their exact covariance. -/
theorem WhiteNoise.integral_fourth_add_past_rectangleVector [IsProbabilityMeasure P]
    (W : WhiteNoise F) {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (R : Fin n → Rectangle)
    (hR : ∀ i, s ≤ (R i).start) (X : Ω → ℝ) (C : Ω → Fin n → ℝ)
    (hX : Measurable[F.filtration s] X) (hC : Measurable[F.filtration s] C)
    (hJ : Integrable (fun ω => (X ω + ∑ i, C ω i * W.value (R i) ω) ^ 4) P) :
    (∫ ω, (X ω + ∑ i, C ω i * W.value (R i) ω) ^ 4 ∂P) =
      ∫ ω, X ω ^ 4 + 6 * X ω ^ 2 * rectangleVectorEnergy R (C ω) +
        3 * rectangleVectorEnergy R (C ω) ^ 2 ∂P := by
  let S (ω : Ω) := (X ω, C ω)
  let V (ω : Ω) (i : Fin n) := W.value (R i) ω
  let μ := P.map S
  let ν := P.map V
  let J (z : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) := (z.1.1 + ∑ i, z.1.2 i * z.2 i) ^ 4
  have hS : Measurable[F.filtration s] S := hX.prodMk hC
  have hSm : Measurable S := hS.mono (F.filtration.le _) le_rfl
  have hV : Measurable V := measurable_pi_lambda _ fun i => W.measurable_value (R i)
  have hSmV : Measurable (fun ω => (S ω, V ω)) := hSm.prodMk hV
  have hJm : Measurable J := by unfold J; fun_prop
  have hInd : IndepFun S V P := indep_of_indep_of_le_left (W.independentFuture s hs n R hR) hS.comap_le
  have hProd : P.map (fun ω => (S ω, V ω)) = μ.prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hSm.aemeasurable hV.aemeasurable).mp hInd
  have hJi : Integrable J (μ.prod ν) := by
    rw [← hProd, integrable_map_measure hJm.aestronglyMeasurable hSmV.aemeasurable]
    exact hJ
  have hcalc (a : ℝ × (Fin n → ℝ)) :
      (∫ y, J (a, y) ∂ν) = a.1 ^ 4 + 6 * a.1 ^ 2 * rectangleVectorEnergy R a.2 +
        3 * rectangleVectorEnergy R a.2 ^ 2 := by
    let lin (y : Fin n → ℝ) := ∑ i, a.2 i * y i
    have hl : Measurable lin := by unfold lin; fun_prop
    have hmap : ν.map lin = gaussianReal 0 (rectangleVectorEnergy R a.2).toNNReal := by
      change (P.map V).map lin = _
      rw [Measure.map_map hl hV]
      exact W.gaussian n R a.2
    have hv : 0 ≤ rectangleVectorEnergy R a.2 := rectangleCovariance_quadratic_nonneg n R a.2
    change (∫ y, (a.1 + lin y) ^ 4 ∂ν) = _
    rw [← integral_map hl.aemeasurable (f := fun y : ℝ => (a.1 + y) ^ 4)
      ((measurable_const.add measurable_id).pow_const 4).aestronglyMeasurable, hmap,
      integral_gaussianReal_shift_fourth, Real.coe_toNNReal _ hv]
  have hRm : Measurable (fun a : ℝ × (Fin n → ℝ) => a.1 ^ 4 + 6 * a.1 ^ 2 * rectangleVectorEnergy R a.2 +
      3 * rectangleVectorEnergy R a.2 ^ 2) := by unfold rectangleVectorEnergy; fun_prop
  change (∫ ω, J (S ω, V ω) ∂P) = _
  rw [← integral_map hSmV.aemeasurable hJm.aestronglyMeasurable, hProd, integral_prod J hJi]
  simp_rw [hcalc]
  exact integral_map hSm.aemeasurable hRm.aestronglyMeasurable

end SBM
