import SBM.UnitRectangleDyadicChaining
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace SBM

theorem measure_abs_gt_le_of_rpow_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {f : Ω → ℝ} (hf : Measurable f) {p A C : ℝ}
    (hp : 0 < p) (hA : 0 < A)
    (hm : ∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂P ≤ ENNReal.ofReal C) :
    P {ω | A < |f ω|} ≤ ENNReal.ofReal (C / A ^ p) := by
  have hAp := Real.rpow_pos_of_pos hA p
  rw [ENNReal.ofReal_div_of_pos hAp]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hAp))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  refine (?_ : ENNReal.ofReal (A ^ p) * P {ω | A < |f ω|} ≤ _).trans hm
  apply (mul_le_mul_left' (measure_mono ?_) _).trans
    (mul_meas_ge_le_lintegral
      (((Real.continuous_rpow_const hp.le).measurable.comp (continuous_abs.measurable.comp hf)).ennreal_ofReal) (ENNReal.ofReal (A ^ p)))
  intro ω hω
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hA.le hω.le hp.le)

/-- The event that all dyadic edges obey the specified Hölder thresholds. -/
def rectangleGoodEdges {Ω : Type*} (X : (ℝ × ℝ) → Ω → ℝ) (γ A : ℝ) : Set Ω :=
  {ω | ∀ n (e : RectangleEdge n),
    |X (rectangleEdgeFinish n e) ω - X (rectangleEdgeStart n e) ω|
      ≤ A * rectangleMesh n ^ γ}

private theorem rectangleEdge_count_le (n : ℕ) :
    (Fintype.card (RectangleEdge n) : ℝ) ≤ 8 * ((2 : ℝ) ^ n) ^ 2 := by
  simp only [RectangleEdge, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hn : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  nlinarith [sq_nonneg ((2 : ℝ) ^ n - 1)]

private theorem rectangleMesh_geometric_rpow (n : ℕ) (b : ℝ) :
    rectangleMesh n ^ b = ((1 / 2 : ℝ) ^ b) ^ n := by
  rw [rectangleMesh, ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    mul_comm, Real.rpow_mul_natCast (by norm_num : 0 ≤ (1 / 2 : ℝ))]

/-- The sum of the dyadic edge failure probabilities is bounded by a
constant times `K / A^p` whenever the Kolmogorov exponent after scaling by
the Hölder threshold is strictly larger than the dimension two. -/
theorem measure_rectangleGoodEdges_compl_le {p q γ : ℝ} (hp : 0 < p)
    (hγ : 0 < γ) (hq : 2 < q - γ * p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (X : (ℝ × ℝ) → Ω → ℝ) (_hX : ∀ z ∈ unitTimeSpaceRectangle, Measurable (X z))
      (K : ℝ) (_hK : 0 ≤ K)
      (_hm : ∀ z ∈ unitTimeSpaceRectangle, ∀ w ∈ unitTimeSpaceRectangle,
        ∫⁻ ω, ENNReal.ofReal (|X z ω - X w ω| ^ p) ∂P ≤
          ENNReal.ofReal (K * dist z w ^ q))
      (A : ℝ) (_hA : 0 < A), P (rectangleGoodEdges X γ A)ᶜ ≤ ENNReal.ofReal (D * K / A ^ p) := by
  let b := q - γ * p
  let z : ℕ → ℝ := fun n ↦ rectangleMesh n ^ (b - 2)
  have hz₀ (n : ℕ) : 0 ≤ z n := Real.rpow_nonneg (rectangleMesh_pos n).le _
  have hs : Summable z := by
    simpa only [z, rectangleMesh_geometric_rpow] using
      summable_geometric_of_lt_one
        (Real.rpow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) _)
        (Real.rpow_lt_one (by norm_num) (by norm_num) (show 0 < b - 2 by linarith))
  refine ⟨8 * ∑' n, z n, mul_nonneg (by norm_num) (tsum_nonneg hz₀), ?_⟩
  intro Ω _ P X hX K hK hm A hA
  let fail (n : ℕ) (e : RectangleEdge n) : Set Ω :=
    {ω | A * rectangleMesh n ^ γ < |X (rectangleEdgeFinish n e) ω - X (rectangleEdgeStart n e) ω|}
  have hq₀ : 0 ≤ q := by nlinarith
  have hb (n : ℕ) (e : RectangleEdge n) :
      P (fail n e) ≤ ENNReal.ofReal (K / A ^ p * rectangleMesh n ^ b) := by
    have hmesh := rectangleMesh_pos n
    have hMeas := (hX _ (rectangleEdgeFinish_mem n e)).sub (hX _ (rectangleEdgeStart_mem n e))
    have hbound := (hm _ (rectangleEdgeFinish_mem n e) _ (rectangleEdgeStart_mem n e)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (dist_rectangleEdge n e) hq₀) hK))
    have he := measure_abs_gt_le_of_rpow_moment P hMeas hp
      (mul_pos hA (Real.rpow_pos_of_pos hmesh γ)) hbound
    have heq :
        K * rectangleMesh n ^ q / (A * rectangleMesh n ^ γ) ^ p =
          K / A ^ p * rectangleMesh n ^ b := by
      rw [Real.mul_rpow hA.le (Real.rpow_nonneg hmesh.le _), ← Real.rpow_mul hmesh.le,
        show b = q - γ * p from rfl, Real.rpow_sub hmesh]
      ring
    simpa only [fail, heq] using he
  have hfail : (rectangleGoodEdges X γ A)ᶜ = ⋃ n, ⋃ e, fail n e := by
    ext ω
    simp only [rectangleGoodEdges, fail, mem_compl_iff, mem_setOf_eq, mem_iUnion, not_forall, not_le]
  have hscale (n : ℕ) : (2 : ℝ) ^ n = (rectangleMesh n)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff (rectangleMesh_pos n).ne').mpr
    rw [rectangleMesh, ← mul_pow]
    norm_num
  have hcell (n : ℕ) : (Fintype.card (RectangleEdge n) : ℝ) *
        (K / A ^ p * rectangleMesh n ^ b) ≤ 8 * (K / A ^ p) * z n := by
    refine (mul_le_mul_of_nonneg_right (rectangleEdge_count_le n) ?_).trans_eq ?_
    · exact mul_nonneg (div_nonneg hK (Real.rpow_nonneg hA.le _))
        (Real.rpow_nonneg (rectangleMesh_pos n).le _)
    · rw [hscale]
      change _ = 8 * (K / A ^ p) * rectangleMesh n ^ (b - 2)
      rw [Real.rpow_sub (rectangleMesh_pos n) b 2, Real.rpow_two]
      field_simp
  rw [hfail]
  have hsum : (∑' n, P (⋃ e, fail n e)) ≤
      ∑' n, ENNReal.ofReal (8 * (K / A ^ p) * z n) := by
    refine ENNReal.tsum_le_tsum fun n ↦ (measure_iUnion_le _).trans ?_
    calc
      _ ≤ ∑' e : RectangleEdge n, ENNReal.ofReal (K / A ^ p * rectangleMesh n ^ b) :=
        ENNReal.tsum_le_tsum (hb n)
      _ = ENNReal.ofReal ((Fintype.card (RectangleEdge n) : ℝ) *
          (K / A ^ p * rectangleMesh n ^ b)) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (Fintype.card (RectangleEdge n) : ℝ))
            (q := K / A ^ p * rectangleMesh n ^ b) (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (8 * (K / A ^ p) * z n) := ENNReal.ofReal_le_ofReal (hcell n)
  refine (measure_iUnion_le _).trans (hsum.trans ?_)
  have hcoeff : 0 ≤ 8 * (K / A ^ p) := by positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hcoeff (hz₀ n))
    (hs.mul_left (8 * (K / A ^ p))), hs.tsum_mul_left]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

/-- Adding a pointwise moment at the corner controls both the rectangle
supremum and the Hölder seminorm, with a single polynomial failure bound. -/
theorem measure_rectangle_oscillation_or_sup_gt {p γ : ℝ} (hp : 8 < p)
    (hγ : 0 < γ) (hγp : γ < 1 / 4 - 2 / p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (X : (ℝ × ℝ) → Ω → ℝ) (_hX : ∀ z ∈ unitTimeSpaceRectangle, Measurable (X z))
      (_hc : ∀ ω, ContinuousOn (fun z ↦ X z ω) unitTimeSpaceRectangle)
      (K : ℝ) (_hK : 0 ≤ K)
      (_h₀ : ∫⁻ ω, ENNReal.ofReal (|X (0, 0) ω| ^ p) ∂P ≤ ENNReal.ofReal K)
      (_hm : ∀ z ∈ unitTimeSpaceRectangle, ∀ w ∈ unitTimeSpaceRectangle,
        ∫⁻ ω, ENNReal.ofReal (|X z ω - X w ω| ^ p) ∂P ≤
          ENNReal.ofReal (K * dist z w ^ (p / 4)))
      (A : ℝ) (_hA : 0 < A),
      P {ω | ¬ ((∀ z ∈ unitTimeSpaceRectangle,
          |X z ω| ≤ (1 + rectangleChainingConstant γ) * A) ∧
        ∀ z ∈ unitTimeSpaceRectangle, ∀ w ∈ unitTimeSpaceRectangle,
          |X z ω - X w ω| ≤ rectangleChainingConstant γ * A * dist z w ^ γ)} ≤
        ENNReal.ofReal (D * K / A ^ p) := by
  have hp₀ : 0 < p := by linarith
  have hq : 2 < p / 4 - γ * p := by
    have hh := mul_lt_mul_of_pos_right hγp hp₀
    rw [sub_mul, div_mul_cancel₀ _ hp₀.ne'] at hh
    linarith
  obtain ⟨D, hD, hprob⟩ := measure_rectangleGoodEdges_compl_le (q := p / 4) hp₀ hγ hq
  refine ⟨D + 1, by positivity, ?_⟩
  intro Ω _ P X hX hc K hK h₀ hm A hA
  have origin : ((0, 0) : ℝ × ℝ) ∈ unitTimeSpaceRectangle := by
    norm_num [unitTimeSpaceRectangle]
  have hbase := measure_abs_gt_le_of_rpow_moment P (hX _ origin) hp₀ hA h₀
  have hDγ := rectangleChainingConstant_nonneg hγ
  refine (measure_mono (t := (rectangleGoodEdges X γ A)ᶜ ∪ {ω | A < |X (0, 0) ω|}) ?_).trans ?_
  · intro ω hω
    by_contra hf
    have hed : ω ∈ rectangleGoodEdges X γ A := not_not.mp (fun h ↦ hf (Or.inl h))
    have hbaseω : |X (0, 0) ω| ≤ A := le_of_not_gt fun h ↦ hf (Or.inr h)
    apply hω
    have hh (z : ℝ × ℝ) (hz : z ∈ unitTimeSpaceRectangle) (w : ℝ × ℝ)
        (hw : w ∈ unitTimeSpaceRectangle) :
        |X z ω - X w ω| ≤ rectangleChainingConstant γ * A * dist z w ^ γ :=
      abs_sub_le_rectangleChaining (hc ω) hγ hA.le hed hz hw
    refine ⟨fun z hz ↦ ?_, hh⟩
    have hdist : dist z (0, 0) ≤ 1 := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨by simpa [abs_of_nonneg hz.1.1] using hz.1.2,
        by simpa [abs_of_nonneg hz.2.1] using hz.2.2⟩
    have hr := (Real.rpow_le_rpow dist_nonneg hdist hγ.le).trans_eq (Real.one_rpow γ)
    have htriangle : |X z ω| ≤ |X z ω - X (0, 0) ω| + |X (0, 0) ω| := by
      simpa using abs_sub_le (X z ω) (X (0, 0) ω) 0
    exact htriangle.trans
      (by linarith [hh z hz (0, 0) origin,
        mul_le_mul_of_nonneg_left hr (mul_nonneg hDγ hA.le)])
  · refine (measure_union_le _ _).trans ?_
    refine (add_le_add (hprob P X hX K hK hm A hA) hbase).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end SBM
