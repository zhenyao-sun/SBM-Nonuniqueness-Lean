import SBM.SelectionLatticeHeatEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Probability.Distributions.Poisson

namespace SBM.SelectionLatticeHeatSemigroup

open MeasureTheory AddCircle ProbabilityTheory
open scoped ComplexConjugate NNReal

open SBM.SelectionLatticeHeatEnergy

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The rate parameter for one direction over a time lag, on a lattice of mesh (h). -/
noncomputable def oneDirectionMean (h t : ℝ) : ℝ≥0 :=
  (t / (2 * h ^ 2)).toNNReal

private def displacement (q : ℕ × ℕ) : ℤ := (q.1 : ℤ) - (q.2 : ℤ)

private noncomputable def jointWeight (a : ℝ≥0) (q : ℕ × ℕ) : ℝ :=
  poissonPMFReal a q.1 * poissonPMFReal a q.2

/-- The mass at displacement (n) from independent Poisson counters for the two directions,
each with jump rate (1/(2h^2)). -/
noncomputable def poissonRow (h t : ℝ) (n : ℤ) : ℝ :=
  ∑' q : ℕ × ℕ, if n = displacement q then jointWeight (oneDirectionMean h t) q else 0

private theorem jointWeight_nonneg (a : ℝ≥0) (q : ℕ × ℕ) : 0 ≤ jointWeight a q :=
  mul_nonneg (poissonPMFReal_nonneg) (poissonPMFReal_nonneg)

private theorem jointWeight_summable (a : ℝ≥0) : Summable (jointWeight a) :=
  (poissonPMFRealSum a).summable.mul_of_nonneg (poissonPMFRealSum a).summable
    (fun _ => poissonPMFReal_nonneg) (fun _ => poissonPMFReal_nonneg)

theorem poissonRow_nonneg (h t : ℝ) (n : ℤ) : 0 ≤ poissonRow h t n :=
  tsum_nonneg fun q => by
    split_ifs
    · exact jointWeight_nonneg _ _
    · exact le_rfl

/-- The complete lattice row is summable and has mass one. -/
theorem poissonRow_hasSum (h t : ℝ) : HasSum (poissonRow h t) 1 := by
  classical
  let a := oneDirectionMean h t
  let w := fun (q : ℕ × ℕ) (n : ℤ) => if n = displacement q then jointWeight a q else 0
  have hpos (q : ℕ × ℕ) (n : ℤ) : 0 ≤ w q n := by
    dsimp [w]
    split_ifs
    · exact jointWeight_nonneg _ _
    · exact le_rfl
  have hq (q : ℕ × ℕ) : HasSum (w q) (jointWeight a q) := by
    simpa only [w] using (hasSum_ite_eq (displacement q) (jointWeight a q))
  have hqs (q : ℕ × ℕ) : (∑' n, w q n) = jointWeight a q := (hq q).tsum_eq
  have hs : Summable (Function.uncurry w) :=
    (summable_prod_of_nonneg (fun z => hpos z.1 z.2)).2
      ⟨fun q => (hq q).summable, by simp_rw [hqs]; exact jointWeight_summable a⟩
  have hswap := ((Equiv.prodComm ℤ (ℕ × ℕ)).summable_iff).mpr hs
  have hswap' : Summable (fun z : ℤ × (ℕ × ℕ) => w z.2 z.1) := hswap
  have hrow : Summable (poissonRow h t) :=
    ((summable_prod_of_nonneg (f := fun z : ℤ × (ℕ × ℕ) => w z.2 z.1)
      (fun z => hpos z.2 z.1)).1 hswap').2
  suffices he : (∑' n, poissonRow h t n) = 1 by simpa only [he] using hrow.hasSum
  change (∑' n : ℤ, ∑' q : ℕ × ℕ, w q n) = 1
  rw [hs.tsum_comm]
  simp_rw [hqs]
  have hp := (poissonPMFRealSum a).summable.tsum_mul_tsum (poissonPMFRealSum a).summable
    (jointWeight_summable a)
  simpa only [(poissonPMFRealSum a).tsum_eq, one_mul] using hp.symm

private theorem norm_fourier_oneCircle (n : ℤ) (u : AddCircle (1 : ℝ)) :
    ‖fourier n u‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private theorem fourier_coeff_one (n : ℤ) :
    fourierCoeff (fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) n = if n = 0 then 1 else 0 := by
  simp only [fourierCoeff, smul_eq_mul, mul_one]
  split_ifs with hn
  · simp only [hn, neg_zero, fourier_zero, integral_const, measureReal_univ_eq_one, one_smul]
  · exact integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
      (fourier_add_half_inv_index (neg_ne_zero.mpr hn) (by norm_num))

private theorem fourier_mul_coeff_series {ι : Type*} [Countable ι]
    {w : ι → ℝ} (hw : Summable w) (hw₀ : ∀ i, 0 ≤ w i) (mode : ι → ℤ)
    (g : C(AddCircle (1 : ℝ), ℂ)) (hg : ∀ u, ‖g u‖ ≤ 1) (n : ℤ) :
    (∑' i, (w i : ℂ) * fourierCoeff g (n - mode i)) =
      fourierCoeff (fun u => (∑' i, (w i : ℂ) * fourier (mode i) u) * g u) n := by
  let F := fun i (u : AddCircle (1 : ℝ)) =>
    fourier (-n) u * ((w i : ℂ) * fourier (mode i) u * g u)
  have hF : HasSum (fun i => ∫ u, F i u ∂haarAddCircle)
      (fourierCoeff (fun u => (∑' i, (w i : ℂ) * fourier (mode i) u) * g u) n) := by
    apply hasSum_integral_of_dominated_convergence (fun i (_ : AddCircle (1 : ℝ)) => w i)
    · intro i
      have hc : Continuous (F i) :=
        (fourier (-n)).continuous.mul ((continuous_const.mul (fourier (mode i)).continuous).mul g.continuous)
      exact hc.aestronglyMeasurable
    · intro i
      filter_upwards with u
      simp only [F, norm_mul, norm_fourier_oneCircle, mul_one, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hw₀ i)]
      exact mul_le_of_le_one_right (hw₀ i) (hg u)
    · exact Filter.Eventually.of_forall fun _ => hw
    · exact integrable_const _
    · filter_upwards with u
      have hs : Summable (fun i => (w i : ℂ) * fourier (mode i) u) := by
        apply Summable.of_norm
        simpa only [norm_mul, norm_fourier_oneCircle, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hw₀ _)] using hw
      exact (hs.hasSum.mul_right (g u)).mul_left (fourier (-n) u)
  have heq (i : ι) :
      (∫ u, F i u ∂haarAddCircle) = (w i : ℂ) * fourierCoeff g (n - mode i) := by
    rw [fourierCoeff, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    simp only [F, smul_eq_mul, show -(n - mode i) = -n + mode i by ring, fourier_add]
    ring
  simpa only [heq] using hF.tsum_eq

private theorem fourier_nat_multiple (n : ℕ) (a : ℤ) (u : AddCircle (1 : ℝ)) :
    fourier ((n : ℤ) * a) u = fourier a u ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, fourier_add, ih, pow_succ]

private theorem poisson_power_hasSum (a : ℝ≥0) (z : ℂ) :
    HasSum (fun n : ℕ => (poissonPMFReal a n : ℂ) * z ^ n)
      (Complex.exp ((a : ℝ) * z - (a : ℝ))) := by
  have he := (NormedSpace.expSeries_div_hasSum_exp ℂ ((a : ℝ) * z)).mul_left
    (Complex.exp (-(a : ℝ)))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add,
    show -((a : ℝ) : ℂ) + (a : ℝ) * z = (a : ℝ) * z - (a : ℝ) by ring] at he
  convert he using 1
  ext n
  simp only [poissonPMFReal, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_natCast, mul_pow]
  ring

private theorem poisson_characteristic {h t : ℝ} (ht : 0 ≤ t) (u : AddCircle (1 : ℝ)) :
    (∑' q : ℕ × ℕ, (jointWeight (oneDirectionMean h t) q : ℂ) * fourier (displacement q) u) =
      multiplier h t u := by
  let a := oneDirectionMean h t
  let zPlus : ℂ := fourier 1 u
  let zMinus : ℂ := fourier (-1) u
  have hz (q : ℕ × ℕ) : fourier (displacement q) u = zPlus ^ q.1 * zMinus ^ q.2 := by
    rw [show displacement q = (q.1 : ℤ) * 1 + (q.2 : ℤ) * (-1) by unfold displacement; ring,
      fourier_add, fourier_nat_multiple, fourier_nat_multiple]
  have heq (q : ℕ × ℕ) : (jointWeight a q : ℂ) * fourier (displacement q) u =
      ((poissonPMFReal a q.1 : ℂ) * zPlus ^ q.1) * ((poissonPMFReal a q.2 : ℂ) * zMinus ^ q.2) := by
    rw [hz, jointWeight, Complex.ofReal_mul]
    ring
  have hs : Summable (fun q : ℕ × ℕ => (jointWeight a q : ℂ) * fourier (displacement q) u) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_fourier_oneCircle, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (jointWeight_nonneg _ _)] using jointWeight_summable a
  have hp := poisson_power_hasSum a zPlus
  have hm := poisson_power_hasSum a zMinus
  change (∑' q : ℕ × ℕ, (jointWeight a q : ℂ) * fourier (displacement q) u) = _
  simp_rw [heq] at hs ⊢
  rw [← hp.summable.tsum_mul_tsum hm.summable hs, hp.tsum_eq, hm.tsum_eq, ← Complex.exp_add,
    multiplier, Complex.ofReal_exp]
  congr 1
  have hzadd : zPlus + zMinus = ((2 * (fourier 1 u).re : ℝ) : ℂ) := by
    rw [show zMinus = conj zPlus from fourier_neg, Complex.add_conj]
  have ha : (a : ℝ) = t / (2 * h ^ 2) :=
    Real.coe_toNNReal _ (div_nonneg ht (by positivity))
  rw [show (a : ℝ) * zPlus - (a : ℝ) + ((a : ℝ) * zMinus - (a : ℝ)) =
    (a : ℝ) * (zPlus + zMinus) - 2 * (a : ℝ) by ring, hzadd, ha]
  push_cast
  ring

/-- At nonnegative times the Fourier coefficient is the real mass of the
difference of the two independent Poisson counters. -/
theorem row_eq_poissonRow {h t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    row h t n = (poissonRow h t n : ℂ) := by
  let a := oneDirectionMean h t
  let g : C(AddCircle (1 : ℝ), ℂ) := ContinuousMap.const _ 1
  have hg (u : AddCircle (1 : ℝ)) : ‖g u‖ ≤ 1 := by simp [g]
  have hs := fourier_mul_coeff_series (jointWeight_summable a) (jointWeight_nonneg a)
    displacement g hg n
  have hsfun (u : AddCircle (1 : ℝ)) :
      (∑' q : ℕ × ℕ, (jointWeight a q : ℂ) * fourier (displacement q) u) * g u =
        multiplier h t u := by
    rw [poisson_characteristic ht]
    simp [g]
  have hterm (q : ℕ × ℕ) :
      (jointWeight a q : ℂ) * fourierCoeff g (n - displacement q) =
        ((if n = displacement q then jointWeight a q else 0 : ℝ) : ℂ) := by
    change _ * fourierCoeff (fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) _ = _
    rw [fourier_coeff_one]
    by_cases he : n = displacement q
    · simp [he]
    · simp [he, sub_ne_zero.mpr he]
  simp_rw [hsfun, hterm] at hs
  rw [row, ← hs, poissonRow, Complex.ofReal_tsum]

/-- Nonnegative masses of the Fourier row. -/
theorem row_re_nonneg {h t : ℝ} (ht : 0 ≤ t) (n : ℤ) : 0 ≤ (row h t n).re := by
  rw [row_eq_poissonRow ht, Complex.ofReal_re]
  exact poissonRow_nonneg h t n

/-- Row mass one, with summability, in the Fourier definition. -/
theorem row_re_hasSum {h t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n => (row h t n).re) 1 := by
  simpa only [row_eq_poissonRow ht, Complex.ofReal_re] using poissonRow_hasSum h t

/-- The spatial cell row is the Poisson walk mass divided by the width of its cell. -/
theorem realCellRow_eq_poissonRow_div {h t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    realCellRow h t x y = poissonRow h t ⌊(y - x) / h + 1 / 2⌋ / h := by
  rw [realCellRow, cellRow, row_eq_poissonRow ht, ← Complex.ofReal_div, Complex.ofReal_re]

private noncomputable def bundledMultiplier (h t : ℝ) : C(AddCircle (1 : ℝ), ℂ) where
  toFun := multiplier h t
  continuous_toFun :=
    Complex.continuous_ofReal.comp <| Real.continuous_exp.comp <|
      continuous_const.mul (continuous_const.sub
        (Complex.continuous_re.comp (fourier (T := 1) 1).continuous))

private theorem multiplier_norm_le_one {h t : ℝ} (ht : 0 ≤ t) (u : AddCircle (1 : ℝ)) :
    ‖multiplier h t u‖ ≤ 1 := by
  have hre := Complex.re_le_norm (fourier (T := 1) 1 u)
  rw [norm_fourier_oneCircle] at hre
  rw [multiplier, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg ht (by positivity)))
    (sub_nonneg.mpr hre)

private theorem multiplier_add_lag (h s t : ℝ) (u : AddCircle (1 : ℝ)) :
    multiplier h (s + t) u = multiplier h s u * multiplier h t u := by
  simp only [multiplier, ← Complex.ofReal_mul, ← Real.exp_add, add_div, neg_add]
  congr 2
  ring

/-- The lattice heat kernel starts from unit mass at displacement zero. -/
theorem row_zero_lag (h : ℝ) (n : ℤ) :
    row h 0 n = if n = 0 then 1 else 0 := by
  have he : multiplier h 0 = (fun _ => 1) := by ext u; simp [multiplier]
  rw [row, he, fourier_coeff_one]

/-- Chapman–Kolmogorov for the Fourier row, in displacement coordinates. -/
theorem row_add_lag {h s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℤ) :
    row h (s + t) n = ∑' k : ℤ, row h s k * row h t (n - k) := by
  have hsum : Summable (row h s) := by
    apply Summable.of_norm
    simpa only [row_eq_poissonRow hs, Complex.norm_real, Real.norm_of_nonneg (poissonRow_nonneg _ _ _)]
      using (poissonRow_hasSum h s).summable
  have hpoint (u : AddCircle (1 : ℝ)) :
      (∑' k : ℤ, (poissonRow h s k : ℂ) * fourier k u) = multiplier h s u := by
    have H := has_pointwise_sum_fourier_series_of_summable
      (f := bundledMultiplier h s) hsum u
    exact (H.congr_fun fun k => by
      change (poissonRow h s k : ℂ) * fourier k u = row h s k * fourier k u
      rw [row_eq_poissonRow hs]).tsum_eq
  have H := fourier_mul_coeff_series (poissonRow_hasSum h s).summable (poissonRow_nonneg h s)
    (fun k : ℤ => k) (bundledMultiplier h t) (multiplier_norm_le_one ht) n
  have hmul : (fun u : AddCircle (1 : ℝ) =>
      (∑' k : ℤ, (poissonRow h s k : ℂ) * fourier k u) * bundledMultiplier h t u) =
        multiplier h (s + t) := by
    funext u
    rw [hpoint]
    exact (multiplier_add_lag h s t u).symm
  change (∑' k : ℤ, (poissonRow h s k : ℂ) * row h t (n - k)) =
    fourierCoeff (fun u => (∑' k : ℤ, (poissonRow h s k : ℂ) * fourier k u) *
      bundledMultiplier h t u) n at H
  rw [hmul] at H
  simpa only [row_eq_poissonRow hs] using H.symm

/-- Chapman–Kolmogorov in real transition masses. -/
theorem poissonRow_add_lag {h s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℤ) :
    poissonRow h (s + t) n = ∑' k : ℤ, poissonRow h s k * poissonRow h t (n - k) := by
  have H := row_add_lag (h := h) hs ht n
  simp only [row_eq_poissonRow (add_nonneg hs ht), row_eq_poissonRow hs, row_eq_poissonRow ht,
    ← Complex.ofReal_mul, ← Complex.ofReal_tsum, Complex.ofReal_inj] at H
  exact H

private noncomputable def symbolRate (h : ℝ) (u : AddCircle (1 : ℝ)) : ℝ :=
  ((fourier (T := 1) 1 u).re - 1) / h ^ 2

private theorem multiplier_eq_exp_rate (h t : ℝ) (u : AddCircle (1 : ℝ)) :
    multiplier h t u = (Real.exp (t * symbolRate h u) : ℂ) := by
  unfold multiplier symbolRate
  congr 2
  ring

private theorem continuous_symbolRate (h : ℝ) : Continuous (symbolRate h) :=
  ((Complex.continuous_re.comp (fourier (T := 1) 1).continuous).sub continuous_const).div_const _

private theorem abs_symbolRate_le (h : ℝ) (u : AddCircle (1 : ℝ)) :
    |symbolRate h u| ≤ 2 / h ^ 2 := by
  have hr := Complex.abs_re_le_norm (fourier (T := 1) 1 u)
  rw [norm_fourier_oneCircle] at hr
  rw [symbolRate, abs_div, abs_of_nonneg (sq_nonneg h)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg h)
  rcases abs_le.mp hr with ⟨hl, hu⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem symbolRate_fourier (h : ℝ) (u : AddCircle (1 : ℝ)) :
    (symbolRate h u : ℂ) =
      (fourier 1 u + fourier (-1) u - 2) / (2 * (h : ℂ) ^ 2) := by
  rw [fourier_neg, Complex.add_conj, symbolRate]
  push_cast
  ring

private theorem hasDerivAt_row_integral (h t : ℝ) (n : ℤ) :
    HasDerivAt (fun s => row h s n)
      (∫ u : AddCircle (1 : ℝ), fourier (-n) u * multiplier h t u *
        (symbolRate h u : ℂ) ∂haarAddCircle) t := by
  let F := fun s (u : AddCircle (1 : ℝ)) => fourier (-n) u * multiplier h s u
  let F' := fun s (u : AddCircle (1 : ℝ)) => F s u * (symbolRate h u : ℂ)
  let B := 2 / h ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF (s : ℝ) : Continuous (F s) :=
    (fourier (-n)).continuous.mul (bundledMultiplier h s).continuous
  have hF' : Continuous (F' t) :=
    (hF t).mul (Complex.continuous_ofReal.comp (continuous_symbolRate h))
  have hbound (u : AddCircle (1 : ℝ)) (s : ℝ) (hs : s ∈ Metric.ball t 1) :
      ‖F' s u‖ ≤ Real.exp ((|t| + 1) * B) * B := by
    have hdist : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hs' : |s| ≤ |t| + 1 := by
      have htri := abs_add_le (s - t) t
      rw [sub_add_cancel] at htri
      linarith
    have hr := abs_symbolRate_le h u
    have hexp : s * symbolRate h u ≤ (|t| + 1) * B := by
      calc
        _ ≤ |s * symbolRate h u| := le_abs_self _
        _ = |s| * |symbolRate h u| := abs_mul _ _
        _ ≤ _ := mul_le_mul hs' hr (abs_nonneg _) (by positivity)
    change ‖fourier (-n) u * multiplier h s u * (symbolRate h u : ℂ)‖ ≤ _
    rw [multiplier_eq_exp_rate, norm_mul, norm_mul, norm_fourier_oneCircle, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul (Real.exp_le_exp.mpr hexp) hr (abs_nonneg _) (Real.exp_pos _).le
  have hdiff (s : ℝ) (u : AddCircle (1 : ℝ)) : HasDerivAt (fun r => F r u) (F' s u) s := by
    have hLin : HasDerivAt (fun r : ℝ => r * symbolRate h u) (symbolRate h u) s := by
      simpa only [one_mul] using (hasDerivAt_id s).mul_const (symbolRate h u)
    have H := (hLin.exp.ofReal_comp).const_mul (fourier (-n) u)
    simp only [F, F', multiplier_eq_exp_rate]
    exact H.congr_deriv (by rw [Complex.ofReal_mul]; ring)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarAddCircle)
    (bound := fun _ => Real.exp ((|t| + 1) * B) * B) (F := F) (F' := F')
    (show (0 : ℝ) < 1 by norm_num)
    (Filter.Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'.aestronglyMeasurable (Filter.Eventually.of_forall hbound) (integrable_const _)
    (Filter.Eventually.of_forall fun u s _ => hdiff s u)
  exact H.2

/-- The real-time derivative of the Fourier row is the centered nearest-neighbor
discrete Laplacian with coefficient (1/(2h^2)). -/
theorem row_hasDerivAt (h t : ℝ) (n : ℤ) :
    HasDerivAt (fun s => row h s n)
      ((row h t (n - 1) + row h t (n + 1) - 2 * row h t n) / (2 * (h : ℂ) ^ 2)) t := by
  apply (hasDerivAt_row_integral h t n).congr_deriv
  let f := fun k (u : AddCircle (1 : ℝ)) => fourier (-k) u * multiplier h t u
  have hi (k : ℤ) : Integrable (f k) (haarAddCircle (T := 1)) := by
    have hc : Continuous (f k) :=
      (fourier (-k)).continuous.mul (bundledMultiplier h t).continuous
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (u : AddCircle (1 : ℝ)) :
      fourier (-n) u * multiplier h t u * (symbolRate h u : ℂ) =
        (f (n - 1) u + f (n + 1) u - 2 * f n u) / (2 * (h : ℂ) ^ 2) := by
    rw [symbolRate_fourier]
    simp only [f, show -(n - 1) = -n + 1 by ring, show -(n + 1) = -n + -1 by ring,
      fourier_add]
    rw [← mul_div_assoc]
    congr 1
    ring
  simp_rw [he]
  rw [integral_div]
  congr 1
  change (∫ u, ((f (n - 1) + f (n + 1)) - fun u => 2 * f n u) u ∂haarAddCircle) =
    (∫ u, f (n - 1) u ∂haarAddCircle) + (∫ u, f (n + 1) u ∂haarAddCircle) -
      2 * (∫ u, f n u ∂haarAddCircle)
  have hsum : Integrable (f (n - 1) + f (n + 1)) (haarAddCircle (T := 1)) :=
    (hi (n - 1)).add (hi (n + 1))
  have htwo : Integrable (fun u => (2 : ℂ) * f n u) (haarAddCircle (T := 1)) :=
    (hi n).const_mul 2
  calc
    _ = (∫ u, f (n - 1) u + f (n + 1) u ∂haarAddCircle) -
        (∫ u, 2 * f n u ∂haarAddCircle) := by
      simpa only [Pi.add_apply, Pi.sub_apply] using integral_sub hsum htwo
    _ = _ := by rw [integral_add (hi (n - 1)) (hi (n + 1)), integral_const_mul]

/-- The generator equation for real-valued transition masses. -/
theorem row_re_hasDerivAt (h t : ℝ) (n : ℤ) :
    HasDerivAt (fun s => (row h s n).re)
      (((row h t (n - 1)).re + (row h t (n + 1)).re - 2 * (row h t n).re) /
        (2 * h ^ 2)) t := by
  have H := (Complex.reCLM.hasFDerivAt.comp t (row_hasDerivAt h t n).hasFDerivAt).hasDerivAt
  apply H.congr_deriv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
    one_smul, Complex.reCLM_apply]
  rw [show 2 * (h : ℂ) ^ 2 = ((2 * h ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.div_ofReal_re, Complex.sub_re, Complex.add_re]
  congr 1
  simp [Complex.mul_re]

end SBM.SelectionLatticeHeatSemigroup
