import SBM.HeatKernel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
open scoped Topology

namespace SBM

theorem heatKernel_neg (t x : ℝ) : heatKernel t (-x) = heatKernel t x := by
  simp [heatKernel]

theorem heatKernel_nonneg (t x : ℝ) : 0 ≤ heatKernel t x := by
  by_cases ht : 0 < t
  · exact (heatKernel_pos ht x).le
  · simp [heatKernel, ht]

theorem heatKernel_le_at_zero {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x ≤ heatKernel t 0 := by
  rw [heatKernel, if_pos ht, heatKernel, if_pos ht]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)

theorem continuous_heatKernel {t : ℝ} (ht : 0 < t) : Continuous (heatKernel t) := by
  have hk : heatKernel t = fun x =>
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x ^ 2) / (2 * t)) :=
    funext fun x => by rw [heatKernel, if_pos ht]
  rw [hk]
  fun_prop

private theorem heatKernel_mul_completeSquare {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y z : ℝ) :
    heatKernel s (x - y) * heatKernel t (y - z) =
      heatKernel (s + t) (x - z) *
        heatKernel (s * t / (s + t)) ((t * x + s * z) / (s + t) - y) := by
  have hst : 0 < s + t := add_pos hs ht
  have hv : 0 < s * t / (s + t) := by positivity
  have hnorm : Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * t) =
      Real.sqrt (2 * Real.pi * (s + t)) * Real.sqrt (2 * Real.pi * (s * t / (s + t))) := by
    rw [← Real.sqrt_mul (show 0 ≤ 2 * Real.pi * s by positivity),
      ← Real.sqrt_mul (show 0 ≤ 2 * Real.pi * (s + t) by positivity)]
    congr 1
    field_simp [hst.ne']
  have hexp : -(x - y) ^ 2 / (2 * s) + -(y - z) ^ 2 / (2 * t) =
      -(x - z) ^ 2 / (2 * (s + t)) +
        -((t * x + s * z) / (s + t) - y) ^ 2 / (2 * (s * t / (s + t))) := by
    field_simp [hs.ne', ht.ne', hst.ne']
    ring
  simp only [heatKernel, if_pos hs, if_pos ht, if_pos hst, if_pos hv]
  calc
    _ = (Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-(x - y) ^ 2 / (2 * s) + -(y - z) ^ 2 / (2 * t)) := by
          rw [Real.exp_add, mul_inv_rev]
          ring
    _ = _ := by
      rw [hnorm, hexp, Real.exp_add, mul_inv_rev]
      ring

theorem integrable_heatKernel_mul_heatKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x z : ℝ) : Integrable (fun y => heatKernel s (x - y) * heatKernel t (y - z)) := by
  simp_rw [heatKernel_mul_completeSquare hs ht x _ z]
  exact (integrable_heatKernel_sub (show 0 < s * t / (s + t) by positivity) _).const_mul _

/-- The free heat kernel composes at positive lags by Gaussian convolution. -/
theorem integral_heatKernel_mul_heatKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x z : ℝ) :
    (∫ y, heatKernel s (x - y) * heatKernel t (y - z)) = heatKernel (s + t) (x - z) := by
  simp_rw [heatKernel_mul_completeSquare hs ht x _ z]
  rw [integral_const_mul, integral_heatKernel_sub (show 0 < s * t / (s + t) by positivity),
    mul_one]

/-- Squaring the kernel gives an explicit mass at twice the lag. -/
theorem integral_sq_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, heatKernel t (x - y) ^ 2) = heatKernel (2 * t) 0 := by
  calc
    _ = ∫ y, heatKernel t (x - y) * heatKernel t (y - x) := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      dsimp only
      rw [show y - x = -(x - y) by ring, heatKernel_neg, pow_two]
    _ = _ := by
      rw [integral_heatKernel_mul_heatKernel ht ht, sub_self, two_mul]

/-- The squared distance between two kernels gives the `L²` time-continuity
estimate used in the positive-time weak-to-mild argument. -/
theorem integral_sq_sub_heatKernel_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    (∫ y, (heatKernel s (x - y) - heatKernel t (x - y)) ^ 2) =
      heatKernel (2 * s) 0 - 2 * heatKernel (s + t) 0 + heatKernel (2 * t) 0 := by
  have hsym (y : ℝ) (r : ℝ) : heatKernel r (y - x) = heatKernel r (x - y) := by
    rw [show y - x = -(x - y) by ring, heatKernel_neg]
  have hi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      Integrable (fun y => heatKernel a (x - y) * heatKernel b (x - y)) := by
    simpa only [hsym] using integrable_heatKernel_mul_heatKernel ha hb x x
  have hss : Integrable (fun y => heatKernel s (x - y) ^ 2) := by
    simpa only [pow_two] using hi hs hs
  have htt : Integrable (fun y => heatKernel t (x - y) ^ 2) := by
    simpa only [pow_two] using hi ht ht
  have hst := (hi hs ht).const_mul 2
  have hcross :
      (∫ y, heatKernel s (x - y) * heatKernel t (x - y)) = heatKernel (s + t) 0 := by
    simpa only [hsym, sub_self] using integral_heatKernel_mul_heatKernel hs ht x x
  calc
    _ = ∫ y, (heatKernel s (x - y) ^ 2 -
        2 * (heatKernel s (x - y) * heatKernel t (x - y))) + heatKernel t (x - y) ^ 2 := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = _ := by
      rw [show (∫ y, (heatKernel s (x - y) ^ 2 -
            2 * (heatKernel s (x - y) * heatKernel t (x - y))) + heatKernel t (x - y) ^ 2) =
          (∫ y, heatKernel s (x - y) ^ 2 - 2 * (heatKernel s (x - y) * heatKernel t (x - y))) +
            (∫ y, heatKernel t (x - y) ^ 2) from
          integral_add (hss.sub hst) htt]
      rw [integral_sub hss hst, integral_const_mul, integral_sq_heatKernel_sub hs,
        integral_sq_heatKernel_sub ht, hcross]

/-- The spatial derivative of the free heat kernel at positive time. -/
theorem hasDerivAt_heatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heatKernel t) (-(x / t) * heatKernel t x) x := by
  have he : HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * t)) (-(2 * x) / (2 * t)) x :=
    (((hasDerivAt_id x).pow 2).neg.div_const (2 * t)).congr_deriv (by simp)
  have hk : heatKernel t = fun y =>
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(y ^ 2) / (2 * t)) :=
    funext fun y => by rw [heatKernel, if_pos ht]
  rw [hk]
  refine (he.exp.const_mul ((Real.sqrt (2 * Real.pi * t))⁻¹)).congr_deriv ?_
  have h : -(2 * x) / (2 * t) = -(x / t) := by ring
  dsimp only
  rw [h]
  ring

theorem deriv_heatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (heatKernel t) x = -(x / t) * heatKernel t x :=
  (hasDerivAt_heatKernel ht x).deriv

private theorem heatKernel_eq_mul_heatKernel_double {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatKernel t x =
      Real.sqrt 2 * Real.exp (-(x ^ 2) / (4 * t)) * heatKernel (2 * t) x := by
  have hnorm : Real.sqrt (2 * Real.pi * (2 * t)) =
      Real.sqrt 2 * Real.sqrt (2 * Real.pi * t) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hexp : -(x ^ 2) / (2 * t) =
      -(x ^ 2) / (4 * t) + -(x ^ 2) / (2 * (2 * t)) := by ring
  rw [heatKernel, if_pos ht, heatKernel, if_pos (by positivity : 0 < 2 * t), hnorm,
    hexp, Real.exp_add]
  have hroot : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  have hnormal : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
  field_simp

private theorem abs_le_sqrt_mul_exp {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |x| ≤ Real.sqrt t * Real.exp (x ^ 2 / (4 * t)) := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  calc
    |x| ≤ Real.sqrt t * (1 + x ^ 2 / (4 * t)) := by
      have hx : |x| ^ 2 = x ^ 2 := sq_abs x
      have hb : 4 * Real.sqrt t * |x| ≤ x ^ 2 + 4 * t := by
        nlinarith [sq_nonneg (|x| - 2 * Real.sqrt t)]
      have hm := mul_le_mul_of_nonneg_left hb hs.le
      rw [show Real.sqrt t * (4 * Real.sqrt t * |x|) = 4 * t * |x| by
        calc
          _ = 4 * Real.sqrt t ^ 2 * |x| := by ring
          _ = _ := by rw [hsq]] at hm
      calc
        |x| ≤ (Real.sqrt t * (x ^ 2 + 4 * t)) / (4 * t) := by
          apply (le_div_iff₀ (show 0 < 4 * t by positivity)).mpr
          simpa only [mul_comm |x|] using hm
        _ = _ := by field_simp [ht.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x ^ 2 / (4 * t))])
      hs.le

/-- Pointwise Gaussian envelope for the first spatial derivative. -/
theorem abs_deriv_heatKernel_le {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |deriv (heatKernel t) x| ≤ Real.sqrt 2 / Real.sqrt t * heatKernel (2 * t) x := by
  have hcoeff : Real.sqrt t / t = (Real.sqrt t)⁻¹ := by
    calc
      _ = Real.sqrt t / (Real.sqrt t) ^ 2 :=
        congrArg (fun a : ℝ => Real.sqrt t / a) (Real.sq_sqrt ht.le).symm
      _ = _ := by field_simp [ne_of_gt (Real.sqrt_pos.mpr ht)]
  rw [deriv_heatKernel ht, abs_mul, abs_neg, abs_div, abs_of_pos ht, abs_of_pos (heatKernel_pos ht x)]
  calc
    _ ≤ (Real.sqrt t * Real.exp (x ^ 2 / (4 * t)) / t) * heatKernel t x :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_le_sqrt_mul_exp ht x) ht.le)
        (heatKernel_nonneg _ _)
    _ = _ := by
      have hdiv : Real.sqrt t * Real.exp (x ^ 2 / (4 * t)) / t =
          (Real.sqrt t)⁻¹ * Real.exp (x ^ 2 / (4 * t)) := by
        rw [mul_div_right_comm, hcoeff]
      rw [heatKernel_eq_mul_heatKernel_double ht, hdiv]
      have he : Real.exp (x ^ 2 / (4 * t)) * Real.exp (-(x ^ 2) / (4 * t)) = 1 := by
        rw [← Real.exp_add, show x ^ 2 / (4 * t) + -(x ^ 2) / (4 * t) = 0 by ring,
          Real.exp_zero]
      calc
        _ = (Real.sqrt 2 * (Real.sqrt t)⁻¹ * heatKernel (2 * t) x) *
            (Real.exp (x ^ 2 / (4 * t)) * Real.exp (-(x ^ 2) / (4 * t))) := by ring
        _ = _ := by rw [he, mul_one, div_eq_mul_inv]

/-- The mass outside radius `R` is bounded by a Gaussian tail uniformly in the center. -/
theorem integral_heatKernel_tail_le {t : ℝ} (ht : 0 < t) {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    (∫ y in {y | R ≤ |x - y|}, heatKernel t (x - y)) ≤
      Real.sqrt 2 * Real.exp (-(R ^ 2) / (4 * t)) := by
  have hdouble : 0 < 2 * t := by positivity
  let C : ℝ := Real.sqrt 2 * Real.exp (-(R ^ 2) / (4 * t))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∫ y in {y | R ≤ |x - y|}, C * heatKernel (2 * t) (x - y) := by
      apply setIntegral_mono_on (integrable_heatKernel_sub ht x).integrableOn
        ((integrable_heatKernel_sub hdouble x).const_mul C).integrableOn
      · exact measurableSet_le measurable_const ((measurable_const.sub measurable_id).abs)
      · intro y hy
        have hy' : R ≤ |x - y| := hy
        have hsq : R ^ 2 ≤ (x - y) ^ 2 := by
          rw [← sq_abs (x - y)]
          exact pow_le_pow_left₀ hR hy' _
        rw [heatKernel_eq_mul_heatKernel_double ht]
        apply mul_le_mul_of_nonneg_right _ (heatKernel_nonneg _ _)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
    _ ≤ ∫ y, C * heatKernel (2 * t) (x - y) :=
      setIntegral_le_integral ((integrable_heatKernel_sub hdouble x).const_mul C)
        (ae_of_all _ fun y => mul_nonneg hC (heatKernel_nonneg _ _))
    _ = C := by rw [integral_const_mul, integral_heatKernel_sub hdouble x, mul_one]

/-- An integrable bound for the translated spatial derivative, with the
`t⁻¹/²` dependence needed to integrate the Duhamel term in time. -/
theorem integrable_deriv_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => deriv (heatKernel t) (x - y)) := by
  have hdouble : 0 < 2 * t := by positivity
  refine ((integrable_heatKernel_sub hdouble x).const_mul
    (Real.sqrt 2 / Real.sqrt t)).mono' ?_ ?_
  · simp only [deriv_heatKernel ht]
    have h : Continuous (fun y : ℝ => -((x - y) / t) * heatKernel t (x - y)) :=
      (((continuous_const.sub continuous_id).div_const t).neg).mul
        ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id))
    exact h.aestronglyMeasurable
  · exact ae_of_all _ (fun y => by
      simpa only [Real.norm_eq_abs] using abs_deriv_heatKernel_le ht (x - y))

theorem integral_abs_deriv_heatKernel_sub_le {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, |deriv (heatKernel t) (x - y)|) ≤ Real.sqrt 2 / Real.sqrt t := by
  have hdouble : 0 < 2 * t := by positivity
  calc
    _ ≤ ∫ y, (Real.sqrt 2 / Real.sqrt t) * heatKernel (2 * t) (x - y) :=
      integral_mono (integrable_deriv_heatKernel_sub ht x).abs
        ((integrable_heatKernel_sub hdouble x).const_mul _) (fun y =>
          abs_deriv_heatKernel_le ht (x - y))
    _ = _ := by rw [integral_const_mul, integral_heatKernel_sub hdouble x, mul_one]

private theorem heatKernel_le_shifted_double {t : ℝ} (ht : 0 < t) {a b : ℝ}
    (hab : |a - b| ≤ 1) :
    heatKernel t a ≤ (Real.sqrt 2 * Real.exp (1 / (2 * t))) * heatKernel (2 * t) b := by
  have hsq : (a - b) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hb : b ^ 2 ≤ 2 * a ^ 2 + 2 := by
    nlinarith [sq_nonneg (2 * a - b)]
  have he : -(a ^ 2) / (2 * t) ≤ 1 / (2 * t) + -(b ^ 2) / (2 * (2 * t)) := by
    apply (mul_le_mul_iff_left₀ (show 0 < 4 * t by positivity)).mp
    convert (show -(2 * a ^ 2) ≤ 2 - b ^ 2 by linarith) using 1 <;>
      field_simp [ht.ne'] <;> ring
  have hkernel {r : ℝ} (hr : 0 < r) (y : ℝ) :
      heatKernel r y = heatKernel r 0 * Real.exp (-(y ^ 2) / (2 * r)) := by
    simp [heatKernel, hr]
  have hzero : heatKernel t 0 = Real.sqrt 2 * heatKernel (2 * t) 0 := by
    simpa using heatKernel_eq_mul_heatKernel_double ht 0
  calc
    _ = (Real.sqrt 2 * heatKernel (2 * t) 0) * Real.exp (-(a ^ 2) / (2 * t)) := by
      rw [hkernel ht, hzero]
    _ ≤ (Real.sqrt 2 * heatKernel (2 * t) 0) *
        Real.exp (1 / (2 * t) + -(b ^ 2) / (2 * (2 * t))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
        (mul_nonneg (by positivity) (heatKernel_nonneg _ _))
    _ = _ := by
      rw [Real.exp_add, hkernel (show 0 < 2 * t by positivity) b]
      ring

/-- At positive lag, spatial differentiation of free heat flow with bounded
measurable data is convolution with the spatial kernel derivative. -/
theorem hasDerivAt_heatFlow {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heatFlow f t) (∫ y, deriv (heatKernel t) (x - y) * f y) x := by
  let K := Real.sqrt 2 / Real.sqrt t
  let C := Real.sqrt 2 * Real.exp (1 / (2 * (2 * t)))
  have hM₀ : 0 ≤ M := (abs_nonneg (f x)).trans (hM x)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hdouble : 0 < 2 * t := by positivity
  have hquad : 0 < 2 * (2 * t) := by positivity
  have hmeas (z : ℝ) : Measurable (fun y => heatKernel t (z - y) * f y) :=
    (((continuous_heatKernel ht).comp (continuous_const.sub continuous_id)).measurable).mul hf
  have hint : Integrable (fun y => heatKernel t (x - y) * f y) := by
    refine ((integrable_heatKernel_sub ht x).mul_const M).mono' (hmeas x).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hM y) (heatKernel_nonneg _ _)
  have hderiv (z y : ℝ) :
      HasDerivAt (fun w => heatKernel t (w - y) * f y)
        (deriv (heatKernel t) (z - y) * f y) z := by
    have hz : HasDerivAt (fun w : ℝ => w - y) 1 z := (hasDerivAt_id z).sub_const y
    simpa only [Function.comp_apply, deriv_heatKernel ht, mul_one] using
      (((hasDerivAt_heatKernel ht (z - y)).comp z hz).mul_const (f y))
  have hbound :
      ∀ᵐ y ∂(volume : Measure ℝ), ∀ z ∈ Metric.ball x 1,
        ‖deriv (heatKernel t) (z - y) * f y‖ ≤ (K * C * M) * heatKernel (2 * (2 * t)) (x - y) := by
    refine ae_of_all _ (fun y z hz => ?_)
    have hzx : |(z - y) - (x - y)| ≤ 1 := by
      rw [show (z - y) - (x - y) = z - x by ring, ← Real.dist_eq]
      exact (Metric.mem_ball.mp hz).le
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (K * heatKernel (2 * t) (z - y)) * M :=
        mul_le_mul (abs_deriv_heatKernel_le ht _) (hM y) (abs_nonneg _)
          (mul_nonneg hK (heatKernel_nonneg _ _))
      _ ≤ (K * (C * heatKernel (2 * (2 * t)) (x - y))) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (heatKernel_le_shifted_double hdouble hzx) hK) hM₀
      _ = _ := by ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y => heatKernel t (z - y) * f y)
    (F' := fun z y => deriv (heatKernel t) (z - y) * f y)
    (show (0 : ℝ) < 1 by norm_num)
    (Filter.Eventually.of_forall (fun z => (hmeas z).aestronglyMeasurable)) hint
    ((integrable_deriv_heatKernel_sub ht x).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    hbound ((integrable_heatKernel_sub hquad x).const_mul (K * C * M))
    (ae_of_all _ (fun y z _ => hderiv z y))).2
  have heq : heatFlow f t = fun z => ∫ y, heatKernel t (z - y) * f y :=
    funext fun z => by rw [heatFlow, if_pos ht]
  rw [heq]
  exact hd

/-- The spatial derivative bound for the homogeneous term with bounded data. -/
theorem abs_deriv_heatFlow_le {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |deriv (heatFlow f t) x| ≤ M * (Real.sqrt 2 / Real.sqrt t) := by
  have hM₀ : 0 ≤ M := (abs_nonneg (f x)).trans (hM x)
  have hd := integrable_deriv_heatKernel_sub ht x
  have hint : Integrable (fun y => |deriv (heatKernel t) (x - y) * f y|) := by
    refine (hd.abs.mul_const M).mono' ?_ ?_
    · simpa only [Real.norm_eq_abs] using
        (hd.aestronglyMeasurable.mul hf.aestronglyMeasurable).norm
    · exact ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
        exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
  rw [(hasDerivAt_heatFlow hf hM ht x).deriv]
  calc
    _ ≤ ∫ y, |deriv (heatKernel t) (x - y) * f y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * |deriv (heatKernel t) (x - y)| := by
      apply integral_mono hint (hd.abs.const_mul M)
      intro y
      dsimp only
      rw [abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_abs_deriv_heatKernel_sub_le ht x) hM₀

private theorem integrable_heatKernel_chain {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => heatKernel s (x - p.1) * heatKernel t (p.1 - p.2))
      ((volume : Measure ℝ).prod volume) := by
  have hm : Continuous (fun p : ℝ × ℝ =>
      heatKernel s (x - p.1) * heatKernel t (p.1 - p.2)) := by
    exact ((continuous_heatKernel hs).comp (continuous_const.sub continuous_fst)).mul
      ((continuous_heatKernel ht).comp (continuous_fst.sub continuous_snd))
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun y => (integrable_heatKernel_sub ht y).const_mul
    (heatKernel s (x - y))), ?_⟩
  simpa only [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)),
    integral_const_mul, integral_heatKernel_sub ht, mul_one] using integrable_heatKernel_sub hs x

/-- The free heat flow is a semigroup on bounded measurable functions, including time zero. -/
theorem heatFlow_semigroup {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ y, |f y| ≤ M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ) :
    heatFlow (heatFlow f t) s x = heatFlow f (s + t) x := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [heatFlow]
  rcases ht.eq_or_lt with rfl | ht
  · simp [heatFlow]
  have hchain := integrable_heatKernel_chain hs ht x
  have hprod : Integrable
      (fun p : ℝ × ℝ => (heatKernel s (x - p.1) * heatKernel t (p.1 - p.2)) * f p.2)
      ((volume : Measure ℝ).prod volume) := by
    refine (hchain.mul_const M).mono'
      (hchain.aestronglyMeasurable.mul (hf.comp measurable_snd).aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))]
      exact mul_le_mul_of_nonneg_left (hM _) (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
  simp only [heatFlow, if_pos hs, if_pos ht, if_pos (add_pos hs ht)]
  calc
    _ = ∫ y, ∫ z, (heatKernel s (x - y) * heatKernel t (y - z)) * f z := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      dsimp only
      rw [← integral_const_mul]
      simp only [mul_assoc]
    _ = ∫ z, ∫ y, (heatKernel s (x - y) * heatKernel t (y - z)) * f z :=
      integral_integral_swap hprod
    _ = _ := by
      simp_rw [integral_mul_const, integral_heatKernel_mul_heatKernel hs ht]

private theorem heatWeight_ratio_le {A t : ℝ} (hA : 0 < A) (ht : 0 < t) (htA : t ≤ A)
    (x y : ℝ) :
    (A + x ^ 2) / (A + y ^ 2) ≤ 8 * (1 + (x - y) ^ 2 / (4 * t)) := by
  have hAy : 0 < A + y ^ 2 := by positivity
  calc
    _ ≤ 2 + 2 * ((x - y) ^ 2 / (A + y ^ 2)) := by
      apply (div_le_iff₀ hAy).mpr
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hAy.ne']
      nlinarith [sq_nonneg (x - 2 * y)]
    _ ≤ 2 + 2 * ((x - y) ^ 2 / t) := by
      have hden : t ≤ A + y ^ 2 := htA.trans (le_add_of_nonneg_right (sq_nonneg _))
      linarith [div_le_div_of_nonneg_left (sq_nonneg (x - y)) ht hden]
    _ = 2 + 8 * ((x - y) ^ 2 / (4 * t)) := by
      field_simp [ht.ne']
      ring
    _ ≤ _ := by linarith

/-- An inverse polynomial weight can be moved across the Gaussian kernel
uniformly for variances at most `A`, at the cost of doubling the variance. -/
theorem heatKernel_mul_inversePolynomial_le {p : ℝ} (hp : 0 < p) :
    ∃ C > (0 : ℝ), ∀ {A t : ℝ}, 0 < A → 0 < t → t ≤ A → ∀ x y : ℝ,
      heatKernel t (x - y) * ((A + y ^ 2) ^ p)⁻¹ ≤
        (C * ((A + x ^ 2) ^ p)⁻¹) * heatKernel (2 * t) (x - y) := by
  let n := ⌈p⌉₊
  let C : ℝ := 1 + 8 ^ p * n.factorial * Real.exp 1 * Real.sqrt 2
  have hnp : p ≤ (n : ℝ) := Nat.le_ceil p
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro A t hA ht htA x y
  let w : ℝ → ℝ := fun z => ((A + z ^ 2) ^ p)⁻¹
  have hw (z : ℝ) : 0 < w z := by dsimp [w]; positivity
  change heatKernel t (x - y) * w y ≤ (C * w x) * heatKernel (2 * t) (x - y)
  let u := (x - y) ^ 2 / (4 * t)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hAy : 0 < A + y ^ 2 := by positivity
  have hAx : 0 < A + x ^ 2 := by positivity
  have hpow : (1 + u) ^ p ≤ (n.factorial : ℝ) * Real.exp 1 * Real.exp u := by
    calc
      _ ≤ (1 + u) ^ n := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hu) hnp
      _ ≤ (n.factorial : ℝ) * Real.exp (1 + u) := by
        have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        rw [mul_comm]
        exact (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp (1 + u) (by positivity) n)
      _ = _ := by rw [Real.exp_add, mul_assoc]
  have hwratio : w y = ((A + x ^ 2) / (A + y ^ 2)) ^ p * w x := by
    dsimp [w]
    rw [Real.div_rpow hAx.le hAy.le]
    field_simp [(Real.rpow_pos_of_pos hAx p).ne', (Real.rpow_pos_of_pos hAy p).ne']
  have hwbound : w y ≤ (8 ^ p * ((n.factorial : ℝ) * Real.exp 1 * Real.exp u)) * w x := by
    rw [hwratio]
    apply mul_le_mul_of_nonneg_right _ (hw x).le
    calc
      _ ≤ (8 * (1 + u)) ^ p :=
        Real.rpow_le_rpow (by positivity) (heatWeight_ratio_le hA ht htA x y) hp.le
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (8 : ℝ)) (by positivity)]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [heatKernel_eq_mul_heatKernel_double ht, neg_div]
  change Real.sqrt 2 * Real.exp (-u) * heatKernel (2 * t) (x - y) * w y ≤ _
  calc
    _ ≤ Real.sqrt 2 * Real.exp (-u) * heatKernel (2 * t) (x - y) *
        ((8 ^ p * ((n.factorial : ℝ) * Real.exp 1 * Real.exp u)) * w x) :=
      mul_le_mul_of_nonneg_left hwbound
        (mul_nonneg (by positivity) (heatKernel_nonneg _ _))
    _ = (C - 1) * w x * heatKernel (2 * t) (x - y) := by
      have he : Real.exp (-u) * Real.exp u = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hbase : C - 1 = 8 ^ p * (n.factorial : ℝ) * Real.exp 1 * Real.sqrt 2 := by
        dsimp [C]; ring
      rw [hbase, ← mul_one (_ * w x * heatKernel (2 * t) (x - y)), ← he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self C zero_le_one) (hw x).le)
      (heatKernel_nonneg _ _)

private theorem integrable_heatKernel_mul_inversePolynomial {p A t : ℝ}
    (hp : 0 < p) (hA : 0 < A) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => heatKernel t (x - y) * ((A + y ^ 2) ^ p)⁻¹) := by
  have hw : Continuous (fun y : ℝ => ((A + y ^ 2) ^ p)⁻¹) :=
    ((Real.continuous_rpow_const hp.le).comp (continuous_const.add (continuous_id.pow 2))).inv₀
      (fun y => (Real.rpow_pos_of_pos (by positivity : 0 < A + y ^ 2) p).ne')
  refine ((integrable_heatKernel_sub ht x).mul_const (A ^ p)⁻¹).mono'
    (((continuous_heatKernel ht).comp (continuous_const.sub continuous_id)).mul hw).aestronglyMeasurable ?_
  exact ae_of_all _ fun y => by
    have hpos : 0 < (A + y ^ 2) ^ p := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (inv_nonneg.mpr hpos.le))]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ hpos (Real.rpow_pos_of_pos hA p)).mpr
        (Real.rpow_le_rpow hA.le (le_add_of_nonneg_right (sq_nonneg y)) hp.le))
      (heatKernel_nonneg _ _)

/-- Free heat flow preserves inverse polynomial weights up to a constant
depending only on the exponent, uniformly over variances at most `A`. -/
theorem heatFlow_inversePolynomial_le {p : ℝ} (hp : 0 < p) :
    ∃ C > (0 : ℝ), ∀ {A t : ℝ}, 0 < A → 0 ≤ t → t ≤ A → ∀ x : ℝ,
      heatFlow (fun y => ((A + y ^ 2) ^ p)⁻¹) t x ≤ C * ((A + x ^ 2) ^ p)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := heatKernel_mul_inversePolynomial_le hp
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro A t hA ht htA x
  let w : ℝ → ℝ := fun y => ((A + y ^ 2) ^ p)⁻¹
  have hw (y : ℝ) : 0 < w y := by dsimp [w]; positivity
  change heatFlow w t x ≤ max 1 C * w x
  rcases ht.eq_or_lt with rfl | ht
  · simpa [heatFlow] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) C) (hw x).le
  have hdouble : 0 < 2 * t := by positivity
  rw [heatFlow, if_pos ht]
  calc
    _ ≤ ∫ y, (C * w x) * heatKernel (2 * t) (x - y) :=
      integral_mono (integrable_heatKernel_mul_inversePolynomial hp hA ht x)
        ((integrable_heatKernel_sub hdouble x).const_mul (C * w x)) (hbound hA ht htA x)
    _ = C * w x := by rw [integral_const_mul, integral_heatKernel_sub hdouble x, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hw x).le

/-- The tail of a Gaussian against the inverse polynomial weight retains the
weight at the center and decays as a Gaussian in the tail radius. -/
theorem integral_heatKernel_inversePolynomial_tail_le {p : ℝ} (hp : 0 < p) :
    ∃ C > (0 : ℝ), ∀ {A t R : ℝ}, 0 < A → 0 < t → t ≤ A → 0 ≤ R → ∀ x : ℝ,
      (∫ y in {y | R ≤ |x - y|}, heatKernel t (x - y) * ((A + y ^ 2) ^ p)⁻¹) ≤
        C * Real.exp (-(R ^ 2) / (8 * t)) * ((A + x ^ 2) ^ p)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := heatKernel_mul_inversePolynomial_le hp
  refine ⟨C * Real.sqrt 2, by positivity, ?_⟩
  intro A t R hA ht htA hR x
  let w : ℝ → ℝ := fun y => ((A + y ^ 2) ^ p)⁻¹
  have hw (y : ℝ) : 0 < w y := by dsimp [w]; positivity
  have hdouble : 0 < 2 * t := by positivity
  change (∫ y in {y | R ≤ |x - y|}, heatKernel t (x - y) * w y) ≤ _
  calc
    _ ≤ ∫ y in {y | R ≤ |x - y|}, (C * w x) * heatKernel (2 * t) (x - y) :=
      setIntegral_mono_on (integrable_heatKernel_mul_inversePolynomial hp hA ht x).integrableOn
        ((integrable_heatKernel_sub hdouble x).const_mul (C * w x)).integrableOn
        (measurableSet_le measurable_const ((measurable_const.sub measurable_id).abs))
        (fun y _ => hbound hA ht htA x y)
    _ = (C * w x) * ∫ y in {y | R ≤ |x - y|}, heatKernel (2 * t) (x - y) := by
      rw [integral_const_mul]
    _ ≤ (C * w x) * (Real.sqrt 2 * Real.exp (-(R ^ 2) / (4 * (2 * t)))) :=
      mul_le_mul_of_nonneg_left (integral_heatKernel_tail_le hdouble hR x) (by positivity)
    _ = _ := by
      rw [show 4 * (2 * t) = 8 * t by ring]
      change (C * w x) * (Real.sqrt 2 * Real.exp (-(R ^ 2) / (8 * t))) = _ * w x
      ring

end SBM
