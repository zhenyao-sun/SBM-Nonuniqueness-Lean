import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set Topology MeasureTheory BoundedContinuousFunction
open scoped ENNReal

namespace SBM

private def boundedRealTest {X : Type*} [TopologicalSpace X] (f : X → ℝ) (hf : Continuous f)
    (B : ℝ) (hB : ∀ x, |f x| ≤ B) : BoundedContinuousFunction X ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * B) fun x y ↦ by
    rw [Real.dist_eq]
    change |f x - f y| ≤ 2 * B
    exact (abs_sub _ _).trans (by linarith [hB x, hB y])

/-- Weak limits inherit a common upper bound on the expectations of a
nonnegative continuous observable. -/
theorem nonnegative_moment_bound_at_weak_limit {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X} (hP : Tendsto P atTop (𝓝 Q))
    {H : X → ℝ} (hH : Continuous H) (hH₀ : ∀ x, 0 ≤ H x) {B : ℝ}
    (h : ∀ n, Integrable H (P n : Measure X) ∧ ∫ x, H x ∂(P n : Measure X) ≤ B) :
    Integrable H (Q : Measure X) ∧ ∫ x, H x ∂(Q : Measure X) ≤ B := by
  let F (k : ℕ) : BoundedContinuousFunction X ℝ :=
    boundedRealTest (fun x ↦ min (H x) k) (hH.min continuous_const) k fun x ↦
      (abs_of_nonneg (le_min (hH₀ x) (Nat.cast_nonneg k))).trans_le (min_le_right _ _)
  have hF_eq (k : ℕ) (x : X) : F k x = min (H x) k := rfl
  have hF₀ (k : ℕ) (x : X) : 0 ≤ F k x := le_min (hH₀ x) (Nat.cast_nonneg k)
  have hF (k : ℕ) : ∫ x, F k x ∂(Q : Measure X) ≤ B := by
    apply le_of_tendsto' (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP (F k))
    intro n
    exact (integral_mono ((F k).integrable _) (h n).1 (fun x ↦ min_le_left _ _)).trans (h n).2
  have hli : (∫⁻ x, ENNReal.ofReal (H x) ∂(Q : Measure X)) ≤ ENNReal.ofReal B := by
    have heq : (fun x ↦ ENNReal.ofReal (H x)) = fun x ↦ ⨆ k : ℕ, ENNReal.ofReal (F k x) := by
      funext x
      obtain ⟨k, hk⟩ := exists_nat_ge (H x)
      refine le_antisymm (le_iSup_of_le k ?_) (iSup_le fun j ↦ ENNReal.ofReal_le_ofReal
        (min_le_left (H x) (j : ℝ)))
      rw [hF_eq, min_eq_left hk]
    rw [heq, lintegral_iSup (fun k ↦ (F k).continuous.measurable.ennreal_ofReal) ?_]
    · refine iSup_le fun k ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((F k).integrable _)
        (ae_of_all _ (hF₀ k))]
      exact ENNReal.ofReal_le_ofReal (hF k)
    · intro k j hkj x
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hkj))
  have hIQ : Integrable H (Q : Measure X) :=
    ⟨hH.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hH₀)).mpr
      (hli.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hIQ (ae_of_all _ hH₀)] at hli
  have hB₀ : 0 ≤ B := (integral_nonneg hH₀).trans (h 0).2
  exact ⟨hIQ, (ENNReal.ofReal_le_ofReal_iff hB₀).mp hli⟩

private def clampReal (R x : ℝ) : ℝ := max (-R) (min x R)

private theorem abs_clampReal_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |clampReal R x| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem abs_sub_clampReal_le_rpow {R p : ℝ} (hR : 0 < R) (hp : 1 < p) (x : ℝ) :
    |x - clampReal R x| ≤ R ^ (-(p - 1)) * |x| ^ p := by
  have hpos : 0 ≤ R ^ (-(p - 1)) * |x| ^ p := by positivity
  by_cases hx : |x| ≤ R
  · obtain ⟨hl, hr⟩ := abs_le.mp hx
    simpa [clampReal, min_eq_left hr, max_eq_right hl] using hpos
  · have htail : R ≤ |x| := le_of_lt (lt_of_not_ge hx)
    have hx₀ : 0 < |x| := hR.trans_le htail
    have hweight : |x| ≤ R ^ (-(p - 1)) * |x| ^ p := by
      rw [Real.rpow_neg hR.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hR _)]
      calc
        _ ≤ |x| * |x| ^ (p - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le htail (by linarith)) hx₀.le
        _ = |x| ^ (1 : ℝ) * |x| ^ (p - 1) := by rw [Real.rpow_one]
        _ = |x| ^ p := by rw [← Real.rpow_add hx₀, show 1 + (p - 1) = p by ring]
    refine le_trans ?_ hweight
    by_cases hx₀' : 0 ≤ x
    · have hRx : R ≤ x := by simpa [abs_of_nonneg hx₀'] using htail
      rw [clampReal, min_eq_right hRx, max_eq_right (by linarith), abs_of_nonneg hx₀',
        abs_of_nonneg (sub_nonneg.mpr hRx)]
      linarith
    · have hxR : x ≤ -R := by
        rw [abs_of_neg (lt_of_not_ge hx₀')] at htail
        linarith
      have hxR' : x ≤ R := hxR.trans (by linarith)
      rw [clampReal, min_eq_left hxR', max_eq_left hxR, abs_of_neg (lt_of_not_ge hx₀'),
        abs_of_nonpos (sub_nonpos.mpr hxR)]
      linarith

private theorem integrable_of_abs_rpow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) {p : ℝ} (hp : 1 < p)
    (h : Integrable (fun x ↦ |g x| ^ p) μ) : Integrable g μ := by
  refine ((integrable_const 1).add h).mono' hg.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : |g x| ≤ 1
  · exact hx.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx)) hp.le
    rw [Real.rpow_one] at hh
    exact hh.trans (le_add_of_nonneg_left zero_le_one)

private theorem abs_integral_sub_clamp_le {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : ProbabilityMeasure X)
    {g : X → ℝ} (hg : Continuous g) {p R : ℝ} (hp : 1 < p) (hR : 0 < R)
    (h : Integrable (fun x ↦ |g x| ^ p) (ν : Measure X)) :
    |(∫ x, g x ∂(ν : Measure X)) - ∫ x, clampReal R (g x) ∂(ν : Measure X)| ≤
      R ^ (-(p - 1)) * ∫ x, |g x| ^ p ∂(ν : Measure X) := by
  let G := boundedRealTest (fun x ↦ clampReal R (g x))
    (continuous_const.max (hg.min continuous_const)) R fun x ↦ abs_clampReal_le hR.le (g x)
  change |(∫ x, g x ∂(ν : Measure X)) - ∫ x, G x ∂(ν : Measure X)| ≤ _
  rw [← integral_sub (integrable_of_abs_rpow hg.measurable hp h) (G.integrable _),
    ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (h.const_mul _) (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    exact abs_sub_clampReal_le_rpow hR hp (g x))

/-- A uniform absolute moment of order strictly greater than one allows an
unbounded continuous test to pass through weak convergence. The moment
bound also holds for the weak limit. -/
theorem tendsto_integral_of_weak_of_uniform_rpow {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X} (hP : Tendsto P atTop (𝓝 Q))
    {g : X → ℝ} (hg : Continuous g) {p B : ℝ} (hp : 1 < p)
    (h : ∀ n, Integrable (fun x ↦ |g x| ^ p) (P n : Measure X) ∧
      ∫ x, |g x| ^ p ∂(P n : Measure X) ≤ B) :
    Tendsto (fun n ↦ ∫ x, g x ∂(P n : Measure X)) atTop (𝓝 (∫ x, g x ∂(Q : Measure X))) := by
  let H := fun x ↦ |g x| ^ p
  have hH : Continuous H := (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp hg.abs
  have hQ := nonnegative_moment_bound_at_weak_limit hP hH
    (fun x ↦ Real.rpow_nonneg (abs_nonneg (g x)) p) h
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hRlim : Tendsto (fun R : ℝ ↦ R ^ (-(p - 1)) * B) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < p - 1 by linarith)).mul_const B
  obtain ⟨R, hR, hεR⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hRlim.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
  let G := boundedRealTest (fun x ↦ clampReal R (g x))
    (continuous_const.max (hg.min continuous_const)) R fun x ↦ abs_clampReal_le hR.le (g x)
  have hweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP G
  filter_upwards [Metric.tendsto_nhds.mp hweak (ε / 3) (by positivity)] with n hn
  have hleft := (abs_integral_sub_clamp_le (P n) hg hp hR (h n).1).trans_lt
    ((mul_le_mul_of_nonneg_left (h n).2 (by positivity)).trans_lt hεR)
  have hright := (abs_integral_sub_clamp_le Q hg hp hR hQ.1).trans_lt
    ((mul_le_mul_of_nonneg_left hQ.2 (by positivity)).trans_lt hεR)
  have hdist := dist_triangle4 (∫ x, g x ∂(P n : Measure X)) (∫ x, G x ∂(P n : Measure X))
    (∫ x, G x ∂(Q : Measure X)) (∫ x, g x ∂(Q : Measure X))
  refine hdist.trans_lt ?_
  have hleft' : dist (∫ x, g x ∂(P n : Measure X)) (∫ x, G x ∂(P n : Measure X)) < ε / 3 :=
    hleft
  have hright' : dist (∫ x, G x ∂(Q : Measure X)) (∫ x, g x ∂(Q : Measure X)) < ε / 3 :=
    dist_comm (∫ x, g x ∂(Q : Measure X)) _ ▸ hright
  linarith

/-- Bounded continuous cylinder multipliers times a product of two continuous
observables pass through weak convergence under uniform fourth moments of
the observables. This includes the tested squares and mixed products. -/
theorem tendsto_integral_tested_product_of_weak_of_uniform_fourth {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X} (hP : Tendsto P atTop (𝓝 Q))
    (c : BoundedContinuousFunction X ℝ) {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) {A B : ℝ}
    (hA : ∀ n, Integrable (fun x ↦ a x ^ 4) (P n : Measure X) ∧
      ∫ x, a x ^ 4 ∂(P n : Measure X) ≤ A)
    (hB : ∀ n, Integrable (fun x ↦ b x ^ 4) (P n : Measure X) ∧
      ∫ x, b x ^ 4 ∂(P n : Measure X) ≤ B) :
    Tendsto (fun n ↦ ∫ x, c x * (a x * b x) ∂(P n : Measure X)) atTop
      (𝓝 (∫ x, c x * (a x * b x) ∂(Q : Measure X))) := by
  let g := fun x ↦ c x * (a x * b x)
  have hg : Continuous g := c.continuous.mul (ha.mul hb)
  refine tendsto_integral_of_weak_of_uniform_rpow hP hg (p := 2)
    (B := ‖c‖ ^ 2 * (A + B)) (by norm_num) fun n ↦ ?_
  have hpoint (x : X) : |g x| ^ (2 : ℝ) ≤ ‖c‖ ^ 2 * (a x ^ 4 + b x ^ 4) := by
    have hc := norm_coe_le_norm c x
    rw [Real.norm_eq_abs] at hc
    rw [Real.rpow_two, show |g x| ^ 2 = g x ^ 2 by rw [sq_abs]]
    have hcsq : c x ^ 2 ≤ ‖c‖ ^ 2 := by
      rw [← sq_abs (c x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hc _
    have hab : (a x * b x) ^ 2 ≤ a x ^ 4 + b x ^ 4 := by
      nlinarith [sq_nonneg (a x ^ 2 - b x ^ 2), sq_nonneg (a x * b x)]
    exact (mul_pow (c x) (a x * b x) 2).le.trans
      (mul_le_mul hcsq hab (sq_nonneg _) (sq_nonneg _))
  have hI : Integrable (fun x ↦ ‖c‖ ^ 2 * (a x ^ 4 + b x ^ 4)) (P n : Measure X) :=
    ((hA n).1.add (hB n).1).const_mul _
  have hJ : Integrable (fun x ↦ |g x| ^ (2 : ℝ)) (P n : Measure X) :=
    hI.mono' ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).comp
      hg.abs).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hpoint x)
  refine ⟨hJ, (integral_mono hJ hI hpoint).trans ?_⟩
  rw [integral_const_mul, integral_add (hA n).1 (hB n).1]
  exact mul_le_mul_of_nonneg_left (add_le_add (hA n).2 (hB n).2) (sq_nonneg _)

end SBM
