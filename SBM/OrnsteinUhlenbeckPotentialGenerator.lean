import SBM.OrnsteinUhlenbeckPotentialInsertion
import SBM.OrnsteinUhlenbeckFreeGenerator
import SBM.PointSourceProfileUniform

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction Nat

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private theorem ouKernel_two_or_more_bound {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    (∑' n, ouKernelTerm A (n + 2) t x y) ∈ Icc 0
      ((B * t) ^ 2 * Real.exp (B * t) * freeOUReferenceKernel t x y) := by
  let b := B * t
  have hb : 0 ≤ b := mul_nonneg hB ht.le
  let k := freeOUReferenceKernel t x y
  have hk : 0 ≤ k := (freeOUReferenceKernel_pos ht x y).le
  have hs := (summable_ouKernelTerm hA hB hAB ht x y).comp_injective
    (fun _ _ h => Nat.add_right_cancel h : Function.Injective (fun n : ℕ => n + 2))
  have hExp : HasSum (fun n : ℕ => b ^ n / n !) (Real.exp b) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ b
  have hMajor := (hExp.mul_left (b ^ 2)).mul_right k
  refine ⟨tsum_nonneg (fun n => (ouKernelTerm_bounds hA hB hAB (n + 2) ht x y).1), ?_⟩
  change (∑' n, ouKernelTerm A (n + 2) t x y) ≤ b ^ 2 * Real.exp b * k
  rw [← hMajor.tsum_eq]
  refine hs.tsum_le_tsum (fun n => ?_) hMajor.summable
  have hfac : (n ! : ℝ) ≤ ((n + 2)! : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2)
  apply (ouKernelTerm_bounds hA hB hAB (n + 2) ht x y).2.trans
  change b ^ (n + 2) / ((n + 2)! : ℝ) * k ≤ _
  rw [pow_add, mul_comm (b ^ n), mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ hk
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (pow_nonneg hb _) (by positivity) hfac) (sq_nonneg b)

private theorem ouKilled_kernel_remainder_le {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouKilledReferenceKernel F B t x y - Real.exp (-(B * t)) *
      (freeOUReferenceKernel t x y + ouKernelTerm (fun z => B - F z) 1 t x y) ∈
      Icc 0 ((B * t) ^ 2 * freeOUReferenceKernel t x y) := by
  let A : ℝ → ℝ := fun z => B - F z
  have hA : Measurable A := measurable_const.sub hF
  have hB := (hFB 0).1.trans (hFB 0).2
  have hAB (z : ℝ) : A z ∈ Icc 0 B :=
    ⟨sub_nonneg.mpr (hFB z).2, sub_le_self _ (hFB z).1⟩
  have hsum (x y : ℝ) : (∑' n, ouKernelTerm A n t x y) =
      freeOUReferenceKernel t x y + ouKernelTerm A 1 t x y + ∑' n, ouKernelTerm A (n + 2) t x y := by
    have h := summable_ouKernelTerm hA hB hAB ht x y
    rw [← h.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, ouKernelTerm]
  change Real.exp (-(B * t)) * (∑' n, ouKernelTerm A n t x y) -
    Real.exp (-(B * t)) * (freeOUReferenceKernel t x y + ouKernelTerm A 1 t x y) ∈ _
  rw [hsum, mul_add, add_sub_cancel_left]
  obtain ⟨h₀, h₁⟩ := ouKernel_two_or_more_bound hA hB hAB ht x y
  refine ⟨mul_nonneg (Real.exp_pos _).le h₀, ?_⟩
  calc
    _ ≤ Real.exp (-(B * t)) * ((B * t) ^ 2 * Real.exp (B * t) * freeOUReferenceKernel t x y) :=
      mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le
    _ = (Real.exp (-(B * t)) * Real.exp (B * t)) * ((B * t) ^ 2 * freeOUReferenceKernel t x y) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private noncomputable def ouKilledBoundedAverage (F : ℝ → ℝ) (B : ℝ)
    (f : ℝ →ᵇ ℝ) (t x : ℝ) : ℝ :=
  ∫ y, ouKilledReferenceKernel F B t x y * f y ∂pointSourceStandardGaussian

private theorem memLp_bounded_test (f : ℝ →ᵇ ℝ) :
    MemLp (f : ℝ → ℝ) 2 pointSourceStandardGaussian :=
  (memLp_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
    (ae_of_all _ fun x => f.norm_coe_le_norm x)

private theorem integral_abs_of_kernel_bound {K : ℝ → ℝ} (hm : Measurable K)
    {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) (x : ℝ)
    (hb : ∀ y, |K y| ≤ c * freeOUReferenceKernel t x y) (f : ℝ →ᵇ ℝ) :
    Integrable (fun y => K y * f y) pointSourceStandardGaussian ∧
      |∫ y, K y * f y ∂pointSourceStandardGaussian| ≤ c * ‖f‖ := by
  have hi := (integrable_freeOUReferenceKernel_mul_right ht x (integrable_const (‖f‖ : ℝ))).const_mul c
  have hp (y : ℝ) : |K y * f y| ≤ c * (freeOUReferenceKernel t x y * ‖f‖) := by
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul (hb y) (f.norm_coe_le_norm y) (abs_nonneg _)
      (mul_nonneg hc (freeOUReferenceKernel_pos ht x y).le)
  have hg := hi.mono' (hm.mul f.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hp y)
  refine ⟨hg, (abs_integral_le_integral_abs.trans (integral_mono hg.abs hi hp)).trans_eq ?_⟩
  rw [integral_const_mul, integral_mul_const, integral_freeOUReferenceKernel ht x, one_mul]

private theorem ouKilledBoundedAverage_first_order_error {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x : ℝ) (f : ℝ →ᵇ ℝ) :
    |ouKilledBoundedAverage F B f t x -
      Real.exp (-(B * t)) *
        (ouAffineAverage f t x + ∫ y, ouKernelTerm (fun z => B - F z) 1 t x y * f y
          ∂pointSourceStandardGaussian)| ≤ (B * t) ^ 2 * ‖f‖ := by
  let A : ℝ → ℝ := fun z => B - F z
  let K := ouKilledReferenceKernel F B t x
  let P := freeOUReferenceKernel t x
  let J := ouKernelTerm A 1 t x
  let c := Real.exp (-(B * t))
  have hB := (hFB 0).1.trans (hFB 0).2
  have hA : Measurable A := measurable_const.sub hF
  have hAB (z : ℝ) : A z ∈ Icc 0 B :=
    ⟨sub_nonneg.mpr (hFB z).2, sub_le_self _ (hFB z).1⟩
  have ha : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
  have hK : Measurable K := ((continuous_ouKilledReferenceKernel hF hFB ht).comp ha).measurable
  have hP : Measurable P := ((continuous_freeOUReferenceKernel ht).comp ha).measurable
  have harg : Measurable (fun y : ℝ => (t, x, y)) := by fun_prop
  have hJ : Measurable J := by
    change Measurable (fun y => ouKernelTerm A 1 t x y)
    exact Measurable.comp (g := fun p : ℝ × ℝ × ℝ => ouKernelTerm A 1 p.1 p.2.1 p.2.2)
      (f := fun y : ℝ => (t, x, y)) (measurable_ouKernelTerm hA 1) harg
  have hp (y : ℝ) : |K y - c * (P y + J y)| ≤ (B * t) ^ 2 * P y := by
    have h : K y - c * (P y + J y) ∈ Icc 0 ((B * t) ^ 2 * P y) :=
      ouKilled_kernel_remainder_le hF hFB ht x y
    rw [abs_of_nonneg h.1]
    exact h.2
  have hnorm := (integral_abs_of_kernel_bound (hK.sub ((hP.add hJ).const_mul c))
    (sq_nonneg (B * t)) ht x hp f).2
  have hki := (ouKilledReferenceKernel_row_memLp_two hF hFB ht x).integrable_mul
    (memLp_bounded_test f)
  have hpi := integrable_freeOUReferenceKernel_mul_right ht x (f.integrable (μ := pointSourceStandardGaussian))
  have hji : Integrable (fun y => J y * f y) pointSourceStandardGaussian := by
    apply (integral_abs_of_kernel_bound hJ (mul_nonneg hB ht.le) ht x _ f).1
    intro y
    obtain ⟨h₀, h₁⟩ := ouKernelTerm_bounds hA hB hAB 1 ht x y
    rw [abs_of_nonneg (show 0 ≤ J y from h₀)]
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, P, J] using h₁
  have hAffine : ouAffineAverage f t x =
      ∫ y, P y * f y ∂pointSourceStandardGaussian := by
    change ouAffineAverage f t x = _
    rw [ouAffineAverage, ← integral_ouTransitionMeasure ht x f, ouTransitionMeasure_eq_map ht x,
      integral_map (by fun_prop : Measurable (fun z : ℝ =>
        Real.sqrt (ouVariance t) * z + ouMean t * x)).aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
  rw [ouKilledBoundedAverage, hAffine]
  have he :
      (∫ y, (K y - c * (P y + J y)) * f y ∂pointSourceStandardGaussian) =
        (∫ y, K y * f y ∂pointSourceStandardGaussian) - c *
          ((∫ y, P y * f y ∂pointSourceStandardGaussian) + ∫ y, J y * f y ∂pointSourceStandardGaussian) := by
    have hKf : Integrable (fun y => K y * f y) pointSourceStandardGaussian := hki
    have hPf : Integrable (fun y => P y * f y) pointSourceStandardGaussian := hpi
    have hCf : Integrable (fun y => c * (P y * f y + J y * f y)) pointSourceStandardGaussian :=
      (hPf.add hji).const_mul c
    rw [← integral_add hPf hji, ← integral_const_mul, ← integral_sub hKf hCf]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  change |(∫ y, K y * f y ∂pointSourceStandardGaussian) - c *
    ((∫ y, P y * f y ∂pointSourceStandardGaussian) + ∫ y, J y * f y ∂pointSourceStandardGaussian)| ≤ _
  rwa [he] at hnorm

private noncomputable def ouPotentialQuotient (F : ℝ → ℝ) (B : ℝ)
    (f : ℝ →ᵇ ℝ) (t x : ℝ) : ℝ :=
  (ouKilledBoundedAverage F B f t x - ouAffineAverage f t x) / t

private theorem ouPotentialQuotient_bound {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x : ℝ) (f : ℝ →ᵇ ℝ) :
    |ouPotentialQuotient F B f t x| ≤ B * ‖f‖ := by
  have ha : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
  have hK := ((continuous_ouKilledReferenceKernel hF hFB ht).comp ha).measurable
  have hP := ((continuous_freeOUReferenceKernel ht).comp ha).measurable
  have hB := (hFB 0).1.trans (hFB 0).2
  let K := ouKilledReferenceKernel F B t x
  let P := freeOUReferenceKernel t x
  have hp (y : ℝ) : |K y - P y| ≤ (B * t) * P y := by
    obtain ⟨h₀, h₁⟩ := ouKilledReferenceKernel_bounds hF hFB ht x y
    rw [abs_of_nonpos (show K y - P y ≤ 0 from sub_nonpos.mpr h₁), neg_sub]
    have hpre : P y - K y ≤ (1 - Real.exp (-(B * t))) * P y := by
      rw [sub_mul, one_mul]
      exact sub_le_sub_left h₀ _
    exact hpre.trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(B * t))])
      (freeOUReferenceKernel_pos ht x y).le)
  have hb := (integral_abs_of_kernel_bound (hK.sub hP) (mul_nonneg hB ht.le) ht x hp f).2
  have hki := (ouKilledReferenceKernel_row_memLp_two hF hFB ht x).integrable_mul
    (memLp_bounded_test f)
  have hpi := integrable_freeOUReferenceKernel_mul_right ht x (f.integrable (μ := pointSourceStandardGaussian))
  have hAffine : ouAffineAverage f t x = ∫ y, P y * f y ∂pointSourceStandardGaussian := by
    rw [ouAffineAverage, ← integral_ouTransitionMeasure ht x f, ouTransitionMeasure_eq_map ht x,
      integral_map (by fun_prop : Measurable (fun z : ℝ =>
        Real.sqrt (ouVariance t) * z + ouMean t * x)).aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
  rw [ouPotentialQuotient, hAffine, abs_div, abs_of_pos ht]
  change |(∫ y, K y * f y ∂pointSourceStandardGaussian) -
    (∫ y, P y * f y ∂pointSourceStandardGaussian)| / t ≤ _
  rw [← integral_sub (show Integrable (fun y => K y * f y) _ from hki)
    (show Integrable (fun y => P y * f y) _ from hpi)]
  have he : (∫ y, K y * f y - P y * f y ∂pointSourceStandardGaussian) =
      ∫ y, (K y - P y) * f y ∂pointSourceStandardGaussian :=
    integral_congr_ae (ae_of_all _ fun _ => by ring)
  rw [he]
  exact (div_le_iff₀ ht).mpr (hb.trans_eq (by ring))

private theorem tendsto_ouPotentialQuotient {F : ℝ → ℝ} (hF : Continuous F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) (x : ℝ) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun t : ℝ => ouPotentialQuotient F B f t x) (𝓝[>] 0) (𝓝 (-(F x * f x))) := by
  let A : ℝ → ℝ := fun z => B - F z
  have hA : Continuous A := continuous_const.sub hF
  have hAB (z : ℝ) : A z ∈ Icc 0 B :=
    ⟨sub_nonneg.mpr (hFB z).2, sub_le_self _ (hFB z).1⟩
  let P : ℝ → ℝ := fun t => ouAffineAverage f t x
  let J : ℝ → ℝ := fun t => ∫ y, ouKernelTerm A 1 t x y * f y ∂pointSourceStandardGaussian
  let c : ℝ → ℝ := fun t => Real.exp (-(B * t))
  let E : ℝ → ℝ := fun t => (ouKilledBoundedAverage F B f t x - c t * (P t + J t)) / t
  have hE : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hb : Continuous (fun t : ℝ => B ^ 2 * t * ‖f‖) := by fun_prop
    have hl : Tendsto (fun t : ℝ => B ^ 2 * t * ‖f‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hb.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
    exact (show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).mono fun t ht => by
      dsimp only [E]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
      exact (div_le_iff₀ ht).mpr
        ((ouKilledBoundedAverage_first_order_error hF.measurable hFB ht x f).trans_eq (by ring))
  have hP : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 (f x)) :=
    (tendsto_ouAffineAverage_zero f x).mono_left nhdsWithin_le_nhds
  have hJ : Tendsto (fun t => J t / t) (𝓝[>] (0 : ℝ)) (𝓝 (A x * f x)) :=
    tendsto_ouKernelTerm_one_mul_div hA hAB x f
  have hcDiff : HasDerivAt c (-B) 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).const_mul B).neg.exp
  have hc : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [c] using hcDiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcQ : Tendsto (fun t => (c t - 1) / t) (𝓝[>] (0 : ℝ)) (𝓝 (-B)) := by
    simpa [c, div_eq_mul_inv, mul_comm] using hcDiff.tendsto_slope_zero_right
  have hsum := (hE.add (hcQ.mul hP)).add (hc.mul hJ)
  have hval : 0 + -B * f x + 1 * (A x * f x) = -(F x * f x) := by dsimp [A]; ring
  rw [hval] at hsum
  apply hsum.congr'
  exact (show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).mono fun t ht => by
    dsimp only [E, ouPotentialQuotient, P, J]
    ring

private theorem tendsto_ouKilledL2_potential_quotient {F : ℝ → ℝ} (hF : Continuous F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) (f : ℝ →ᵇ ℝ) :
    ∃ hV : MemLp (fun x => -(F x * f x)) 2 pointSourceStandardGaussian,
      Tendsto (fun t : ℝ => t⁻¹ •
        (ouKilledL2Semigroup hF.measurable hFB (Real.toNNReal t) (ouBoundedToLp f) -
          ouFreeL2Semigroup (Real.toNNReal t) (ouBoundedToLp f)))
        (𝓝[>] 0) (𝓝 (hV.toLp (fun x => -(F x * f x)))) := by
  let v : ℝ → ℝ := fun x => -(F x * f x)
  have hv : Measurable v := (hF.measurable.mul f.continuous.measurable).neg
  have hBound (x : ℝ) : |v x| ≤ B * ‖f‖ := by
    dsimp only [v]
    rw [abs_neg, abs_mul, abs_of_nonneg (hFB x).1]
    exact mul_le_mul (hFB x).2 (f.norm_coe_le_norm x) (abs_nonneg _)
      ((hFB 0).1.trans (hFB 0).2)
  have hV : MemLp v 2 pointSourceStandardGaussian :=
    (memLp_const (B * ‖f‖)).mono' hv.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hBound x)
  refine ⟨hV, ?_⟩
  let W : GaussianL2 := hV.toLp v
  let u := ouBoundedToLp f
  let Q := fun t : ℝ => t⁻¹ • (ouKilledL2Semigroup hF.measurable hFB (Real.toNNReal t) u -
    ouFreeL2Semigroup (Real.toNNReal t) u)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hRep (t : ℝ) (ht : 0 < t) : ⇑(Q t) =ᵐ[pointSourceStandardGaussian] ouPotentialQuotient F B f t := by
    let s := Real.toNNReal t
    have hs : 0 < (s : ℝ) := by simpa [s, Real.coe_toNNReal _ ht.le] using ht
    let T := ouKilledL2Semigroup hF.measurable hFB s u
    let P := ouFreeL2Semigroup s u
    have hT := ouKilledL2Operator_apply_ae hF.measurable hFB hs u
    rw [← ouKilledL2Semigroup_of_pos hF.measurable hFB hs, show (s : ℝ) = t from Real.coe_toNNReal _ ht.le] at hT
    have hP := ouFreeL2_affineAverage_ae s f
    rw [show (s : ℝ) = t from Real.coe_toNNReal _ ht.le] at hP
    have hu := BoundedContinuousFunction.coeFn_toLp 2 pointSourceStandardGaussian ℝ f
    filter_upwards [Lp.coeFn_smul t⁻¹ (T - P), Lp.coeFn_sub T P, hT, hP] with x hq hd h₁ h₂
    change (t⁻¹ • (T - P)) x = _
    rw [hq, Pi.smul_apply, smul_eq_mul, hd, Pi.sub_apply, show T x = _ from h₁,
      show P x = ouAffineAverage f t x from h₂, ouPotentialQuotient, ouKilledBoundedAverage]
    rw [div_eq_mul_inv, mul_comm t⁻¹]
    congr 2
    exact integral_congr_ae (hu.mono fun y hy => by
      change ouKilledReferenceKernel F B t x y * u y = _
      rw [show u y = f y from hy])
  have he (t : ℝ) (ht : 0 < t) : ‖Q t - W‖ ^ 2 =
      ∫ x, (ouPotentialQuotient F B f t x - v x) ^ 2 ∂pointSourceStandardGaussian := by
    rw [gaussianL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (Q t) W, hRep t ht, hV.coeFn_toLp] with x ha hb hc
    rw [ha, Pi.sub_apply, hb, show W x = v x from hc]
  have h := tendsto_integral_filter_of_norm_le_const
    (μ := pointSourceStandardGaussian) (l := 𝓝[>] (0 : ℝ))
    (F := fun t x => (ouPotentialQuotient F B f t x - v x) ^ 2)
    (f := fun _ => (0 : ℝ))
  rw [integral_zero] at h
  have hm : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x => (ouPotentialQuotient F B f t x - v x) ^ 2)
        pointSourceStandardGaussian :=
    hp.mono fun t ht => by
      have hmeas : AEStronglyMeasurable (fun x => ouPotentialQuotient F B f t x - v x)
          pointSourceStandardGaussian :=
        ((Lp.stronglyMeasurable (Q t)).aestronglyMeasurable.congr (hRep t ht)).sub
          hv.aestronglyMeasurable
      simpa only [pow_two] using hmeas.mul hmeas
  have hb : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂pointSourceStandardGaussian,
      ‖(ouPotentialQuotient F B f t x - v x) ^ 2‖ ≤ (2 * (B * ‖f‖)) ^ 2 :=
    hp.mono fun t ht => ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact (abs_sub _ _).trans ((add_le_add (ouPotentialQuotient_bound hF.measurable hFB ht x f)
        (hBound x)).trans_eq (by ring))
  have hl := h hm ⟨_, hb⟩ (ae_of_all _ fun x => by
    simpa only [v, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((tendsto_ouPotentialQuotient hF hFB x f).sub (tendsto_const_nhds (x := v x))).pow 2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := (Real.continuous_sqrt.tendsto 0).comp hl
  have he' : (fun t => Real.sqrt (∫ x, (ouPotentialQuotient F B f t x - v x) ^ 2
      ∂pointSourceStandardGaussian)) =ᶠ[𝓝[>] (0 : ℝ)] (fun t => ‖Q t - W‖) :=
    hp.mono fun t ht => by dsimp only; rw [← he t ht, Real.sqrt_sq (norm_nonneg _)]
  exact (by simpa only [Real.sqrt_zero, Function.comp_def] using hh :
    Tendsto (fun t => Real.sqrt (∫ x, (ouPotentialQuotient F B f t x - v x) ^ 2
      ∂pointSourceStandardGaussian)) (𝓝[>] (0 : ℝ)) (𝓝 0)).congr' he'

/-- The strong right derivative is (L-F) on bounded (C^3) tests with
bounded derivatives, for a bounded continuous stationary potential. -/
theorem tendsto_ouKilledL2_generator {F : ℝ → ℝ} (hF : Continuous F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) (f : ℝ →ᵇ ℝ) (hf : ContDiff ℝ 3 (f : ℝ → ℝ))
    {M : ℝ} (hM : 0 ≤ M) (h₁ : ∀ x, |deriv (f : ℝ → ℝ) x| ≤ M)
    (h₂ : ∀ x, |iteratedDeriv 2 (f : ℝ → ℝ) x| ≤ M)
    (h₃ : ∀ x, |iteratedDeriv 3 (f : ℝ → ℝ) x| ≤ M) :
    ∃ hL : MemLp (fun x => ouFreeDifferential f x - F x * f x) 2 pointSourceStandardGaussian,
      Tendsto (fun t : ℝ => t⁻¹ •
        (ouKilledL2Semigroup hF.measurable hFB (Real.toNNReal t) (ouBoundedToLp f) - ouBoundedToLp f))
        (𝓝[>] 0) (𝓝 (hL.toLp (fun x => ouFreeDifferential f x - F x * f x))) := by
  obtain ⟨hL, hFree⟩ := tendsto_ouFreeL2_generator f hf hM h₁ h₂ h₃
  obtain ⟨hV, hPot⟩ := tendsto_ouKilledL2_potential_quotient hF hFB f
  have h : MemLp (fun x => ouFreeDifferential f x - F x * f x) 2 pointSourceStandardGaussian := by
    simpa only [Pi.add_apply, sub_eq_add_neg] using hL.add hV
  refine ⟨h, ?_⟩
  have he : hL.toLp (ouFreeDifferential f) + hV.toLp (fun x => -(F x * f x)) =
      h.toLp (fun x => ouFreeDifferential f x - F x * f x) := by
    simpa only [Pi.add_apply, sub_eq_add_neg] using (MemLp.toLp_add hL hV).symm
  have hsum := hFree.add hPot
  rw [he] at hsum
  apply hsum.congr
  intro t
  rw [← smul_add]
  congr 1
  abel

end SBM
