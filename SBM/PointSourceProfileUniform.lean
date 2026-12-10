import SBM.PointSourceStrengthProfile
import Mathlib.Topology.UniformSpace.Dini

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace SBM

private theorem pointSourceBarrier_le_const_div {C d s : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hs : 0 < s) (x : ℝ) :
    pointSourceGaussianBarrier C d s x ≤ C / s := by
  unfold pointSourceGaussianBarrier
  apply mul_le_of_le_one_right (div_nonneg hC hs.le)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sq_nonneg x)) hs.le)

private theorem regularized_timeOne_lipschitz {q e M : ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsRegularizedPointSource q e 0 u) (hq : 0 ≤ q) (he : 0 < e) (hM : 0 ≤ M)
    (hB : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ∀ x, u (r, x) ≤ M) :
    LipschitzWith ⟨2 * M + M ^ 2, by positivity⟩ (fun x => u (1, x)) := by
  let a : ℝ := 1 / 2
  let f : ℝ → ℝ := fun x => u (a, x)
  let g : ℝ × ℝ → ℝ := fun p => -(1 / 2 : ℝ) * u p ^ 2
  let N : ℝ := (1 / 2) * M ^ 2
  have ha : (0 : ℝ) ≤ a := by norm_num [a]
  have ha₁ : a < 1 := by norm_num [a]
  have hdv : 0 < 1 - a := sub_pos.mpr ha₁
  have hf : Measurable f := hu.1.comp (measurable_const.prodMk measurable_id)
  have hg : Measurable g := (hu.1.pow_const 2).const_mul _
  have hfB (x : ℝ) : |f x| ≤ M := by
    dsimp only [f]
    rw [abs_of_nonneg (hu.2 a ha x).1]
    exact hB a ⟨le_rfl, ha₁.le⟩ x
  have hgB (r : ℝ) (hr : r ∈ Ioo a 1) (x : ℝ) : |g (r, x)| ≤ N := by
    simp only [g, N, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg (u (r, x)))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hu.2 r (ha.trans hr.1.le) x).1 (hB r ⟨hr.1.le, hr.2.le⟩ x) 2)
      (by norm_num)
  have hinit : Measurable (fun z => q * heatKernel e (z - 0)) := by
    simpa only [sub_zero] using (continuous_heatKernel he).measurable.const_mul q
  have hinitB (x : ℝ) : |q * heatKernel e (x - 0)| ≤ q * heatKernel e 0 := by
    rw [abs_of_nonneg (mul_nonneg hq (heatKernel_nonneg _ _))]
    exact mul_le_mul_of_nonneg_left (heatKernel_le_at_zero he _) hq
  have heq : (fun x => u (1, x)) =
      fun x => heatFlow f (1 - a) x + heatDuhamel g a 1 x := by
    funext x
    rw [quadraticAbsorption_restart hinit hu.1 ha ha₁.le hinitB
      (fun r hr z => by rw [abs_of_nonneg (hu.2 r hr.1.le z).1]
                        exact (hu.uniform_bound hq he hr.1.le z).2)
      (fun z => (hu.2 a ha z).2.2) (fun z => (hu.2 1 zero_le_one z).2.2) x,
      quadraticAbsorptionMap, show heatDuhamel g a 1 x =
        -(1 / 2 : ℝ) * heatDuhamel (fun p => u p ^ 2) a 1 x from
          heatDuhamel_const_mul _ _ _ _ _]
    dsimp only [f]
    ring
  have hF (x : ℝ) := hasDerivAt_heatFlow hf hfB hdv x
  have hD (x : ℝ) : HasDerivAt (fun x => heatFlow f (1 - a) x + heatDuhamel g a 1 x)
      (deriv (heatFlow f (1 - a)) x + heatDuhamelSpatialDerivative g a 1 x) x := by
    rw [(hF x).deriv]
    exact (hF x).add (hasDerivAt_heatDuhamel hg ha₁.le hgB x)
  rw [heq]
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hD x).differentiableAt) ?_
  intro x
  change |deriv (fun x => heatFlow f (1 - a) x + heatDuhamel g a 1 x) x| ≤ _
  rw [(hD x).deriv]
  refine (abs_add_le _ _).trans ((add_le_add
    (abs_deriv_heatFlow_le hf hfB hdv x)
    (abs_heatDuhamelSpatialDerivative_le hg ha₁.le hgB x)).trans_eq ?_)
  change M * (Real.sqrt 2 / Real.sqrt (1 - a)) +
    2 * N * Real.sqrt 2 * Real.sqrt (1 - a) = 2 * M + M ^ 2
  have hs : Real.sqrt (1 - a) = Real.sqrt 2 / 2 := by
    dsimp only [a]
    rw [show (1 : ℝ) - 1 / 2 = 2 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs₀ : Real.sqrt 2 ≠ 0 := by positivity
  rw [hs, show Real.sqrt 2 / (Real.sqrt 2 / 2) = 2 by field_simp [hs₀]]
  dsimp only [N]
  rw [show 2 * (1 / 2 * M ^ 2) * Real.sqrt 2 * (Real.sqrt 2 / 2) =
      (1 / 2 * M ^ 2) * Real.sqrt 2 ^ 2 by ring, hsq]
  ring

/-- All finite-strength time-one point-source profiles have a common
Lipschitz bound. The bound survives Gaussian regularization. -/
theorem exists_pointSourceLimit_timeOne_lipschitz : ∃ L : ℝ≥0, ∀ {q : ℝ}, 0 ≤ q →
    ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u → LipschitzWith L (fun x => u (1, x)) := by
  have hd : (0 : ℝ) < 1 / 3 := by norm_num
  obtain ⟨C, hC, hSuper⟩ := exists_pointSourceGaussianBarrier_supersolution hd
    (show (1 / 3 : ℝ) < 1 / 2 by norm_num)
  let M := 2 * C
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let L : ℝ≥0 := ⟨2 * M + M ^ 2, by positivity⟩
  refine ⟨L, ?_⟩
  intro q hq u hu
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he₀ : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose U hU using fun n : ℕ => exists_isRegularizedPointSource hq (he n) 0
  have hScale : ∀ᶠ n in atTop, q * Real.sqrt (e n) ≤ C * Real.sqrt (2 * Real.pi) := by
    have hconv : Tendsto (fun n => q * Real.sqrt (e n)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, mul_zero] using he₀.sqrt.const_mul q
    exact (hconv.eventually (eventually_lt_nhds (by positivity : 0 < C * Real.sqrt (2 * Real.pi)))).mono
      (fun _ h => h.le)
  have hL : ∀ᶠ n in atTop, LipschitzWith L (fun x => U n (1, x)) := by
    filter_upwards [hScale] with n hn
    apply regularized_timeOne_lipschitz (hU n) hq (he n) hM
    intro r hr x
    have hr₀ : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hr.1
    have h := (hU n).le_shiftedGaussianBarrier hq (he n) hC hd
      (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) hn
      (fun ht x => by rw [pointSourceGaussianResidual_eq_deriv C (1 / 3) ht]; exact hSuper ht x)
      hr₀ x
    exact h.trans ((pointSourceBarrier_le_const_div hC.le hd.le (by positivity) x).trans
      ((div_le_iff₀ (show 0 < r + e n by positivity)).mpr (by
        dsimp only [M]
        nlinarith [mul_nonneg hC.le (show 0 ≤ 2 * (r + e n) - 1 by linarith [hr.1, he n])])))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact le_of_tendsto
    ((hu.tendsto_of_sequence he he₀ hU zero_lt_one x).dist
      (hu.tendsto_of_sequence he he₀ hU zero_lt_one y))
    (hL.mono fun _ hn => hn.dist_le_mul x y)

/-- The integer-strength monotone limit is a continuous profile, and every
sufficiently large real strength approximates it uniformly in space. -/
theorem exists_pointSourceProfile_uniform {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2) :
    ∃ C > (0 : ℝ), ∃ L : ℝ≥0, ∃ F : ℝ → ℝ,
      LipschitzWith L F ∧
      (∀ x, 0 ≤ F x ∧ F x ≤ pointSourceGaussianBarrier C d 1 x) ∧
      (∀ {q : ℝ}, 0 ≤ q → ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u →
        ∀ x, u (1, x) ≤ F x) ∧
      ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {u : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 u →
          ∀ x, F x - u (1, x) ∈ Icc 0 e := by
  obtain ⟨L, hL⟩ := exists_pointSourceLimit_timeOne_lipschitz
  obtain ⟨C, hC, V, F, hV, _, hF⟩ := exists_monotone_pointSourceProfile hd hd'
  have hvL (n : ℕ) : LipschitzWith L (fun x => V n (1, x)) := hL (Nat.cast_nonneg n) (hV n)
  have hFL : LipschitzWith L F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto_of_tendsto' ((hF x).2.1.dist (hF y).2.1) tendsto_const_nhds
      (fun n => (hvL n).dist_le_mul x y)
  have hupper {q : ℝ} (hq : 0 ≤ q) {u : ℝ × ℝ → ℝ} (hu : IsPointSourceLimit q 0 u) (x : ℝ) :
      u (1, x) ≤ F x := by
    obtain ⟨n, hn⟩ := exists_nat_ge q
    apply ge_of_tendsto (hF x).2.1
    exact (eventually_ge_atTop n).mono fun m hm => hu.le_of_strength_le (hV m) hq
      (hn.trans (by exact_mod_cast hm)) zero_lt_one x
  refine ⟨C, hC, L, F, hFL, fun x => (hF x).2.2, hupper, ?_⟩
  intro e he
  have htail : Tendsto (fun x : ℝ => C * Real.exp (-d * x ^ 2)) atTop (𝓝 0) := by
    have hExp := Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hd))
    simpa only [mul_zero] using hExp.const_mul C
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htail.eventually (eventually_lt_nhds he))
  have hcpt : TendstoUniformlyOn (fun (n : ℕ) x => V n (1, x)) F atTop (Icc (-R) R) :=
    Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
      (fun n => (hvL n).continuous.continuousOn) (fun x _ => (hF x).1)
      hFL.continuous.continuousOn (fun x _ => (hF x).2.1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hcpt e he)
  refine ⟨N, ?_⟩
  intro q hq u hu x
  have hq₀ := (Nat.cast_nonneg N).trans hq
  have h₀ := sub_nonneg.mpr (hupper hq₀ hu x)
  refine ⟨h₀, ?_⟩
  by_cases hx : x ∈ Icc (-R) R
  · have hsmall := hN N le_rfl x hx
    have hNx := (hV N).le_of_strength_le hu (Nat.cast_nonneg N) hq zero_lt_one x
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hupper (Nat.cast_nonneg N) (hV N) x))] at hsmall
    linarith
  · have hRx : R ≤ |x| := by
      by_contra! h
      exact hx (abs_le.mp h.le)
    have hb := (hF x).2.2.2
    have hsmall := hR |x| hRx
    rw [sq_abs] at hsmall
    unfold pointSourceGaussianBarrier at hb
    simp only [div_one] at hb
    linarith [(hu.2.1 1 zero_lt_one x).1]

end SBM
