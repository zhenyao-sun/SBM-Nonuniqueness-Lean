import SBM.OrnsteinUhlenbeckGaussian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set
open scoped Nat

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- An insertion of a spatial potential into a relative OU kernel. The
time integral is over the open simplex (0 < r < t). -/
noncomputable def ouKernelInsertion (A : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (t x y : ℝ) : ℝ :=
  ∫ r in Ioo 0 t, ∫ z, freeOUReferenceKernel (t - r) x z * A z * f r z y
    ∂pointSourceStandardGaussian

private theorem measurable_ouKernelInsertion_integrand {A : ℝ → ℝ}
    (hA : Measurable A) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) :
    Measurable (fun p : ((ℝ × ℝ × ℝ) × ℝ) × ℝ =>
      freeOUReferenceKernel (p.1.1.1 - p.1.2) p.1.1.2.1 p.2 *
        A p.2 * f p.1.2 p.2 p.1.1.2.2) := by
  have h₁ : Measurable (fun p : ((ℝ × ℝ × ℝ) × ℝ) × ℝ =>
      (p.1.1.1 - p.1.2, p.1.1.2.1, p.2)) := by fun_prop
  have h₂ : Measurable (fun p : ((ℝ × ℝ × ℝ) × ℝ) × ℝ =>
      (p.1.2, p.2, p.1.1.2.2)) := by fun_prop
  exact ((measurable_freeOUReferenceKernel.comp h₁).mul
    (hA.comp measurable_snd)).mul (hf.comp h₂)

theorem measurable_ouKernelInsertion {A : ℝ → ℝ} (hA : Measurable A)
    {f : ℝ → ℝ → ℝ → ℝ} (hf : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) :
    Measurable (fun p : ℝ × ℝ × ℝ => ouKernelInsertion A f p.1 p.2.1 p.2.2) := by
  let g : ((ℝ × ℝ × ℝ) × ℝ) → ℝ := fun p =>
    ∫ z, freeOUReferenceKernel (p.1.1 - p.2) p.1.2.1 z * A z * f p.2 z p.1.2.2
      ∂pointSourceStandardGaussian
  have hg : Measurable g :=
    (measurable_ouKernelInsertion_integrand (A := A) hA (f := f) hf).stronglyMeasurable.integral_prod_right'.measurable
  have hs : MeasurableSet {p : (ℝ × ℝ × ℝ) × ℝ | p.2 ∈ Ioo 0 p.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.fst)
  have hh : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ =>
      if p.2 ∈ Ioo 0 p.1.1 then g p else 0) :=
    Measurable.ite hs hg measurable_const
  have heq : (fun p : ℝ × ℝ × ℝ =>
      ∫ r, if r ∈ Ioo 0 p.1 then g (p, r) else 0) =
        fun p => ouKernelInsertion A f p.1 p.2.1 p.2.2 :=
    funext fun p => by
      simpa only [Set.indicator, ouKernelInsertion, g] using
        (integral_indicator (μ := volume) (f := fun r => g (p, r))
          (measurableSet_Ioo (a := (0 : ℝ)) (b := p.1)))
  rw [← heq]
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

/-- The term with (n) insertions of the potential. -/
noncomputable def ouKernelTerm (A : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0 => freeOUReferenceKernel
  | n + 1 => ouKernelInsertion A (ouKernelTerm A n)

theorem measurable_ouKernelTerm {A : ℝ → ℝ} (hA : Measurable A) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ × ℝ => ouKernelTerm A n p.1 p.2.1 p.2.2) := by
  induction n with
  | zero => exact measurable_freeOUReferenceKernel
  | succ n hn => exact measurable_ouKernelInsertion hA hn

private noncomputable def ouSeriesBound (B : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (B * t) ^ n / n !

private theorem ouSeriesBound_nonneg {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ ouSeriesBound B n t := by unfold ouSeriesBound; positivity

private theorem integral_ouSeriesBound {B t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∫ r in Ioo 0 t, B * ouSeriesBound B n r) = ouSeriesBound B (n + 1) t := by
  have hfun (r : ℝ) : B * ouSeriesBound B n r = (B ^ (n + 1) / n !) * r ^ n := by
    simp only [ouSeriesBound, mul_pow, pow_succ]
    ring
  simp_rw [hfun, integral_const_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, ouSeriesBound, mul_pow, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

private theorem ouInner_bounds {A f : ℝ → ℝ} (hA : Measurable A) (hf : Measurable f)
    {B C : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (x y : ℝ)
    (hF : ∀ z, f z ∈ Icc 0 (C * freeOUReferenceKernel r z y)) :
    Integrable (fun z => freeOUReferenceKernel s x z * A z * f z) pointSourceStandardGaussian ∧
      (∫ z, freeOUReferenceKernel s x z * A z * f z ∂pointSourceStandardGaussian) ∈
        Icc 0 (B * C * freeOUReferenceKernel (s + r) x y) := by
  let k := freeOUReferenceKernel
  let g : ℝ → ℝ := fun z => k s x z * A z * f z
  let G : ℝ → ℝ := fun z => (B * C) * (k s x z * k r z y)
  have hmap : Continuous (fun z : ℝ => (x, z)) := continuous_const.prodMk continuous_id
  have hk : Measurable (fun z : ℝ => k s x z) :=
    ((continuous_freeOUReferenceKernel hs).comp hmap).measurable
  have hg : Measurable g := (hk.mul hA).mul hf
  have hG : Integrable G pointSourceStandardGaussian :=
    (integrable_freeOUReferenceKernel_mul hs hr x y).const_mul _
  have hp (z : ℝ) : g z ∈ Icc 0 (G z) := by
    have hk₀ := (freeOUReferenceKernel_pos hs x z).le
    have ha := hAB z
    have hfr := hF z
    refine ⟨mul_nonneg (mul_nonneg hk₀ ha.1) hfr.1, ?_⟩
    calc
      g z ≤ (k s x z * B) * (C * k r z y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha.2 hk₀) hfr.2 hfr.1 (mul_nonneg hk₀ hB)
      _ = G z := by dsimp only [G]; ring
  have hi : Integrable g pointSourceStandardGaussian :=
    hG.mono' hg.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hp z).1]
      exact (hp z).2)
  refine ⟨hi, integral_nonneg fun z => (hp z).1, ?_⟩
  calc
    _ ≤ ∫ z, G z ∂pointSourceStandardGaussian := integral_mono hi hG fun z => (hp z).2
    _ = _ := by dsimp [G, k]; rw [integral_const_mul, integral_freeOUReferenceKernel_mul hs hr]

private theorem ouInsertion_bounds_aux {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Measurable (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2))
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : ℝ)
    (hF : ∀ r ∈ Ioo 0 t, ∀ z, f r z y ∈
      Icc 0 (ouSeriesBound B n r * freeOUReferenceKernel r z y)) :
    IntegrableOn (fun r => ∫ z, freeOUReferenceKernel (t - r) x z * A z * f r z y
      ∂pointSourceStandardGaussian) (Ioo 0 t) ∧
      ouKernelInsertion A f t x y ∈ Icc 0
        (ouSeriesBound B (n + 1) t * freeOUReferenceKernel t x y) := by
  let k := freeOUReferenceKernel
  let g : ℝ → ℝ → ℝ := fun r z => k (t - r) x z * A z * f r z y
  let m : ℝ → ℝ := fun r => B * ouSeriesBound B n r * k t x y
  have hgm : Measurable (fun p : ℝ × ℝ => g p.1 p.2) := by
    have hk : Measurable (fun p : ℝ × ℝ => (t - p.1, x, p.2)) :=
      (measurable_const.sub measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
    have hh : Measurable (fun p : ℝ × ℝ => (p.1, p.2, y)) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    change Measurable (fun p : ℝ × ℝ =>
      freeOUReferenceKernel (t - p.1) x p.2 * A p.2 * f p.1 p.2 y)
    exact ((measurable_freeOUReferenceKernel.comp hk).mul
      (hA.comp measurable_snd)).mul (hf.comp hh)
  have hm : IntegrableOn m (Ioo 0 t) := by
    refine (Continuous.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    unfold m ouSeriesBound
    fun_prop
  have his (r : ℝ) (hr : r ∈ Ioo 0 t) :
      (∫ z, g r z ∂pointSourceStandardGaussian) ∈ Icc 0 (m r) := by
    have hmap : Measurable (fun z : ℝ => (r, z, y)) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have hf' : Measurable (fun z => f r z y) := hf.comp hmap
    simpa only [sub_add_cancel] using
      (ouInner_bounds hA hf' hB hAB (sub_pos.mpr hr.2) hr.1 x y (hF r hr)).2
  have hg' : IntegrableOn (fun r => ∫ z, g r z ∂pointSourceStandardGaussian) (Ioo 0 t) :=
    hm.mono' hgm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => by
        rw [Real.norm_of_nonneg (his r hr).1]
        exact (his r hr).2))
  refine ⟨hg', ?_⟩
  change (∫ r in Ioo 0 t, ∫ z, g r z ∂pointSourceStandardGaussian) ∈ _
  refine ⟨setIntegral_nonneg measurableSet_Ioo fun r hr => (his r hr).1, ?_⟩
  calc
    _ ≤ ∫ r in Ioo 0 t, m r := setIntegral_mono_on hg' hm measurableSet_Ioo
      fun r hr => (his r hr).2
    _ = _ := by dsimp [m, k]; rw [integral_mul_const, integral_ouSeriesBound ht]

/-- Each Dyson term for a nonnegative bonus is nonnegative and bounded by
the free kernel times the scalar exponential-series coefficient. -/
theorem ouKernelTerm_bounds {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouKernelTerm A n t x y ∈ Icc 0
      ((B * t) ^ n / n ! * freeOUReferenceKernel t x y) := by
  change ouKernelTerm A n t x y ∈ Icc 0 (ouSeriesBound B n t * freeOUReferenceKernel t x y)
  induction n generalizing t x y with
  | zero =>
      exact ⟨(freeOUReferenceKernel_pos ht x y).le, by simp [ouKernelTerm, ouSeriesBound]⟩
  | succ n ih =>
      exact (ouInsertion_bounds_aux hA hB hAB (measurable_ouKernelTerm hA n) n ht x y
        fun r hr z => ih hr.1 z y).2

private theorem hasSum_ouSeriesBound (B t : ℝ) :
    HasSum (fun n => ouSeriesBound B n t) (Real.exp (B * t)) := by
  simpa only [ouSeriesBound, Real.exp_eq_exp_ℝ] using
    (NormedSpace.expSeries_div_hasSum_exp ℝ (B * t))

theorem summable_ouKernelTerm {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Summable (fun n => ouKernelTerm A n t x y) :=
  ((hasSum_ouSeriesBound B t).mul_right (freeOUReferenceKernel t x y)).summable.of_norm_bounded
    fun n => by
      obtain ⟨h₀, h₁⟩ := ouKernelTerm_bounds hA hB hAB n ht x y
      rw [Real.norm_of_nonneg h₀]
      exact h₁

/-- A nonnegative homogeneous Volterra subsolution dominated by the free
kernel vanishes. The bound is iterated on the same finite time interval. -/
theorem ouInsertion_subsolution_eq_zero {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    {w : ℝ → ℝ → ℝ → ℝ}
    (hw : Measurable (fun p : ℝ × ℝ × ℝ => w p.1 p.2.1 p.2.2))
    {T : ℝ}
    (hBound : ∀ t ∈ Ioc 0 T, ∀ x y, w t x y ∈ Icc 0 (freeOUReferenceKernel t x y))
    (hEq : ∀ t ∈ Ioc 0 T, ∀ x y, w t x y ≤ ouKernelInsertion A w t x y)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x y : ℝ) : w t x y = 0 := by
  have hAll (n : ℕ) (s : ℝ) (hs : s ∈ Ioc 0 T) (x y : ℝ) :
      w s x y ∈ Icc 0 (ouSeriesBound B n s * freeOUReferenceKernel s x y) := by
    induction n generalizing s x y with
    | zero => simpa [ouSeriesBound] using hBound s hs x y
    | succ n ih =>
        refine ⟨(hBound s hs x y).1, (hEq s hs x y).trans ?_⟩
        exact (ouInsertion_bounds_aux hA hB hAB hw n hs.1 x y
          fun r hr z => ih r ⟨hr.1, hr.2.le.trans hs.2⟩ z y).2.2
  have hz := ((hasSum_ouSeriesBound B t).mul_right (freeOUReferenceKernel t x y)).summable.tendsto_atTop_zero
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hz
    (fun n => (hAll n t ht x y).2)) (hBound t ht x y).1

private theorem ouKernelInsertion_tsum {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouKernelInsertion A (fun r z y => ∑' n, ouKernelTerm A n r z y) t x y =
      ∑' n, ouKernelTerm A (n + 1) t x y := by
  let k := freeOUReferenceKernel
  let g : ℕ → ℝ → ℝ → ℝ := fun n r z => k (t - r) x z * A z * ouKernelTerm A n r z y
  let G : ℕ → ℝ → ℝ := fun n r => ∫ z, g n r z ∂pointSourceStandardGaussian
  have hterm (n : ℕ) (r : ℝ) (hr : r ∈ Ioo 0 t) (z : ℝ) :
      ouKernelTerm A n r z y ∈ Icc 0 (ouSeriesBound B n r * k r z y) :=
    ouKernelTerm_bounds hA hB hAB n hr.1 z y
  have hp (n : ℕ) (r : ℝ) (hr : r ∈ Ioo 0 t) (z : ℝ) : 0 ≤ g n r z :=
    mul_nonneg (mul_nonneg (freeOUReferenceKernel_pos (sub_pos.mpr hr.2) _ _).le (hAB z).1)
      (hterm n r hr z).1
  have hInner (r : ℝ) (hr : r ∈ Ioo 0 t) (n : ℕ) :
      Integrable (g n r) pointSourceStandardGaussian ∧
        G n r ∈ Icc 0 (B * ouSeriesBound B n r * k t x y) := by
    have hmap : Measurable (fun z : ℝ => (r, z, y)) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have hm : Measurable (fun z => ouKernelTerm A n r z y) :=
      (measurable_ouKernelTerm hA n).comp hmap
    simpa only [sub_add_cancel] using
      (ouInner_bounds hA hm hB hAB (sub_pos.mpr hr.2) hr.1 x y (hterm n r hr))
  have hEqual (r : ℝ) (hr : r ∈ Ioo 0 t) :
      (∫ z, k (t - r) x z * A z * (∑' n, ouKernelTerm A n r z y)
        ∂pointSourceStandardGaussian) = ∑' n, G n r := by
    have hnorm (n : ℕ) : (∫ z, ‖g n r z‖ ∂pointSourceStandardGaussian) = G n r := by
      simp_rw [Real.norm_of_nonneg (hp n r hr _), G]
    have hsum : Summable (fun n => ∫ z, ‖g n r z‖ ∂pointSourceStandardGaussian) := by
      simp_rw [hnorm]
      exact ((hasSum_ouSeriesBound B r).mul_left B |>.mul_right (k t x y)).summable.of_norm_bounded
        fun n => by
          rw [Real.norm_of_nonneg (hInner r hr n).2.1]
          exact (hInner r hr n).2.2
    rw [integral_tsum_of_summable_integral_norm (fun n => (hInner r hr n).1) hsum]
    congr 1
    funext z
    simp only [g, tsum_mul_left]
  have hOuter (n : ℕ) : IntegrableOn (G n) (Ioo 0 t) :=
    (ouInsertion_bounds_aux hA hB hAB (measurable_ouKernelTerm hA n) n ht x y (hterm n)).1
  have hnorm (n : ℕ) :
      (∫ r in Ioo 0 t, ‖G n r‖) = ouKernelTerm A (n + 1) t x y := by
    rw [ouKernelTerm, ouKernelInsertion]
    exact setIntegral_congr_fun measurableSet_Ioo
      (fun r hr => Real.norm_of_nonneg (hInner r hr n).2.1)
  have hsum : Summable (fun n => ∫ r in Ioo 0 t, ‖G n r‖) := by
    simp_rw [hnorm]
    exact (summable_ouKernelTerm hA hB hAB ht x y).comp_injective Nat.succ_injective
  rw [ouKernelInsertion]
  rw [setIntegral_congr_fun measurableSet_Ioo hEqual]
  exact (integral_tsum_of_summable_integral_norm hOuter hsum).symm

/-- The convergent insertion series solves the kernel equation with a
bounded nonnegative bonus. -/
theorem ouKernelTerm_tsum_eq_free_add_insertion {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    (∑' n, ouKernelTerm A n t x y) = freeOUReferenceKernel t x y +
      ouKernelInsertion A (fun r z y => ∑' n, ouKernelTerm A n r z y) t x y := by
  rw [ouKernelInsertion_tsum hA hB hAB ht x y]
  exact (summable_ouKernelTerm hA hB hAB ht x y).tsum_eq_zero_add

/-- A deterministic positive series for bounded killing, obtained by adding
the bonus (B-F) to the free generator and removing the scalar shift (B). -/
noncomputable def ouKilledReferenceKernel (F : ℝ → ℝ) (B t x y : ℝ) : ℝ :=
  Real.exp (-(B * t)) * ∑' n, ouKernelTerm (fun z => B - F z) n t x y

private theorem ouBonus_mem_Icc {F : ℝ → ℝ} {B : ℝ}
    (hF : ∀ z, F z ∈ Icc 0 B) (z : ℝ) : B - F z ∈ Icc 0 B :=
  ⟨sub_nonneg.mpr (hF z).2, sub_le_self _ (hF z).1⟩

private theorem ouKernelTerm_eq_zero_of_nonpos (A : ℝ → ℝ) (n : ℕ)
    {t : ℝ} (ht : t ≤ 0) (x y : ℝ) : ouKernelTerm A n t x y = 0 := by
  cases n with
  | zero =>
    have hv : ¬ 0 < ouVariance t := by
      unfold ouVariance
      linarith [Real.one_le_exp_iff.mpr (neg_nonneg.mpr ht)]
    simp [ouKernelTerm, freeOUReferenceKernel_eq_density, ouDensity, heatKernel, hv]
  | succ n =>
    simp [ouKernelTerm, ouKernelInsertion, Ioo_eq_empty_of_le ht]

theorem measurable_ouKilledReferenceKernel {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) :
    Measurable (fun p : ℝ × ℝ × ℝ => ouKilledReferenceKernel F B p.1 p.2.1 p.2.2) := by
  let A : ℝ → ℝ := fun z => B - F z
  have hA : Measurable A := measurable_const.sub hF
  have hB := (hFB 0).1.trans (hFB 0).2
  have hS (p : ℝ × ℝ × ℝ) : Summable (fun n => ouKernelTerm A n p.1 p.2.1 p.2.2) := by
    by_cases hp : 0 < p.1
    · exact summable_ouKernelTerm hA hB (ouBonus_mem_Icc hFB) hp _ _
    · simp only [ouKernelTerm_eq_zero_of_nonpos A _ (le_of_not_gt hp)]
      exact summable_zero
  have hm : Measurable (fun p : ℝ × ℝ × ℝ => ∑' n, ouKernelTerm A n p.1 p.2.1 p.2.2) := by
    refine measurable_of_tendsto_metrizable (f := fun n p =>
      ∑ i ∈ Finset.range n, ouKernelTerm A i p.1 p.2.1 p.2.2)
      (fun n => Finset.measurable_sum _ fun i _ => measurable_ouKernelTerm hA i) ?_
    exact tendsto_pi_nhds.mpr fun p => (hS p).hasSum.tendsto_sum_nat
  exact ((measurable_const.mul measurable_fst).neg.exp).mul hm

/-- Positive lower and upper Gaussian bounds at every positive time for the
bounded-potential kernel constructed by the series. -/
theorem ouKilledReferenceKernel_bounds {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouKilledReferenceKernel F B t x y ∈ Icc
      (Real.exp (-(B * t)) * freeOUReferenceKernel t x y) (freeOUReferenceKernel t x y) := by
  have hB := (hFB 0).1.trans (hFB 0).2
  let A : ℝ → ℝ := fun z => B - F z
  have hA : Measurable A := measurable_const.sub hF
  have hAB : ∀ z, A z ∈ Icc 0 B := ouBonus_mem_Icc hFB
  have hs := summable_ouKernelTerm hA hB hAB ht x y
  have hnon (n : ℕ) : 0 ≤ ouKernelTerm A n t x y :=
    (ouKernelTerm_bounds hA hB hAB n ht x y).1
  have h₀ : freeOUReferenceKernel t x y ≤ ∑' n, ouKernelTerm A n t x y := by
    change ouKernelTerm A 0 t x y ≤ _
    exact hs.le_tsum 0 (fun n _ => hnon n)
  have hm := (hasSum_ouSeriesBound B t).mul_right (freeOUReferenceKernel t x y)
  have h₁ : (∑' n, ouKernelTerm A n t x y) ≤ Real.exp (B * t) * freeOUReferenceKernel t x y := by
    rw [← hm.tsum_eq]
    exact hs.tsum_le_tsum (fun n => (ouKernelTerm_bounds hA hB hAB n ht x y).2) hm.summable
  have he := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (-(B * t))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at he
  exact ⟨mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le, he⟩

/-- A fixed positive time has a uniform lower bound on both compact
rectangles needed by the spectral argument. -/
theorem ouKilledReferenceKernel_compact_lower {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (R : ℝ) :
    ∃ c > (0 : ℝ), ∀ x y : ℝ, |x| ≤ max R 1 → |y| ≤ max R 1 →
      c ≤ ouKilledReferenceKernel F B t x y := by
  obtain ⟨d, hd, h⟩ := freeOUReferenceKernel_compact_lower (R := max R 1) ht
  refine ⟨Real.exp (-(B * t)) * d, mul_pos (Real.exp_pos _) hd, ?_⟩
  intro x y hx hy
  exact (mul_le_mul_of_nonneg_left (h x y hx hy) (Real.exp_pos _).le).trans
    (ouKilledReferenceKernel_bounds hF hFB ht x y).1

end SBM
