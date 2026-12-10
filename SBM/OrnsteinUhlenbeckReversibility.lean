import SBM.OrnsteinUhlenbeckSeriesConcatenation

open MeasureTheory Set Filter
open scoped ENNReal Nat Topology

namespace SBM

private theorem ouKernelTerm_one_symm (A : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouKernelTerm A 1 t x y = ouKernelTerm A 1 t y x := by
  simp only [ouKernelTerm, ouKernelInsertion]
  have hrw (f : ℝ → ℝ) : (∫ r in Ioo 0 t, f r) = ∫ r in Ioo 0 t, f (t - r) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_comp_sub_left f, sub_self, sub_zero]
  conv_rhs => rw [hrw]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have htr : 0 < t - r := sub_pos.mpr hr.2
  dsimp only
  rw [sub_sub_cancel]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [freeOUReferenceKernel_symm htr x z, freeOUReferenceKernel_symm hr.1 z y]
    ring

private theorem ouKernelTerm_tail_bound {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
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
  have hfac : (n ! : ℝ) ≤ ((n + 2)! : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2)
  apply (ouKernelTerm_bounds hA hB hAB (n + 2) ht x y).2.trans
  change b ^ (n + 2) / ((n + 2)! : ℝ) * k ≤ _
  rw [pow_add, mul_comm (b ^ n), mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ hk
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (pow_nonneg hb _) (by positivity) hfac) (sq_nonneg b)

/-- Reversal of the zero- and one-insertion terms implies a quadratic
small-time bound for the skew part of the full killed kernel. -/
theorem ouKilledReferenceKernel_le_reverse_add_quadratic {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouKilledReferenceKernel F B t x y ≤ ouKilledReferenceKernel F B t y x +
      (B * t) ^ 2 * freeOUReferenceKernel t x y := by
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
  change Real.exp (-(B * t)) * (∑' n, ouKernelTerm A n t x y) ≤
    Real.exp (-(B * t)) * (∑' n, ouKernelTerm A n t y x) + _
  rw [hsum x y, hsum y x, ← freeOUReferenceKernel_symm ht x y, ouKernelTerm_one_symm A ht x y,
    mul_add, mul_add]
  have hTail := mul_le_mul_of_nonneg_left (ouKernelTerm_tail_bound hA hB hAB ht x y).2
    (Real.exp_pos (-(B * t))).le
  have h₀ := mul_nonneg (Real.exp_pos (-(B * t))).le
    (ouKernelTerm_tail_bound hA hB hAB ht y x).1
  have he : Real.exp (-(B * t)) * ((B * t) ^ 2 * Real.exp (B * t) * freeOUReferenceKernel t x y) =
      (B * t) ^ 2 * freeOUReferenceKernel t x y := by
    calc
      _ = (Real.exp (-(B * t)) * Real.exp (B * t)) * ((B * t) ^ 2 * freeOUReferenceKernel t x y) := by ring
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [he] at hTail
  linarith

private theorem asymmetric_bound_add {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {s t C D : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hS : ∀ x y, ouKilledReferenceKernel F B s x y ≤
      ouKilledReferenceKernel F B s y x + C * freeOUReferenceKernel s x y)
    (hT : ∀ x y, ouKilledReferenceKernel F B t x y ≤
      ouKilledReferenceKernel F B t y x + D * freeOUReferenceKernel t x y) (x y : ℝ) :
    ouKilledReferenceKernel F B (s + t) x y ≤ ouKilledReferenceKernel F B (s + t) y x +
      (C + D) * freeOUReferenceKernel (s + t) x y := by
  let k := freeOUReferenceKernel
  let K := ouKilledReferenceKernel F B
  have hm : Measurable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) :=
    measurable_ouKilledReferenceKernel hF hFB
  have hPos {r : ℝ} (hr : 0 < r) (a b : ℝ) : 0 ≤ K r a b :=
    (mul_nonneg (Real.exp_pos _).le (freeOUReferenceKernel_pos hr a b).le).trans
      (ouKilledReferenceKernel_bounds hF hFB hr a b).1
  have hUp {r : ℝ} (hr : 0 < r) (a b : ℝ) : K r a b ≤ k r a b :=
    (ouKilledReferenceKernel_bounds hF hFB hr a b).2
  let f : ℝ → ℝ := fun z => K s x z * K t z y
  let g : ℝ → ℝ := fun z => K s z x * K t y z
  let m : ℝ → ℝ := fun z => (C + D) * (k s x z * k t z y)
  have hf : Integrable f pointSourceStandardGaussian := by
    have ha : Measurable (fun z : ℝ => (s, x, z)) := by fun_prop
    have hb : Measurable (fun z : ℝ => (t, z, y)) := by fun_prop
    have hf : Measurable f := by
      change Measurable (fun z => K s x z * K t z y)
      exact ((Measurable.comp (g := fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) (f := fun z : ℝ => (s, x, z)) hm ha).mul
        (Measurable.comp (g := fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) (f := fun z : ℝ => (t, z, y)) hm hb))
    refine (integrable_freeOUReferenceKernel_mul hs ht x y).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hPos hs x z) (hPos ht z y))]
    exact mul_le_mul (hUp hs x z) (hUp ht z y) (hPos ht z y) (freeOUReferenceKernel_pos hs x z).le
  have hg : Integrable g pointSourceStandardGaussian := by
    have ha : Measurable (fun z : ℝ => (s, z, x)) := by fun_prop
    have hb : Measurable (fun z : ℝ => (t, y, z)) := by fun_prop
    have hg : Measurable g := by
      change Measurable (fun z => K s z x * K t y z)
      exact ((Measurable.comp (g := fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) (f := fun z : ℝ => (s, z, x)) hm ha).mul
        (Measurable.comp (g := fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) (f := fun z : ℝ => (t, y, z)) hm hb))
    refine (integrable_freeOUReferenceKernel_mul ht hs y x).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hPos hs z x) (hPos ht y z)), mul_comm]
    exact mul_le_mul (hUp ht y z) (hUp hs z x) (hPos hs z x) (freeOUReferenceKernel_pos ht y z).le
  have hi : Integrable m pointSourceStandardGaussian :=
    (integrable_freeOUReferenceKernel_mul hs ht x y).const_mul _
  have hMono (z : ℝ) : f z ≤ g z + m z := by
    have hsK : K s z x ≤ k s x z := (hUp hs z x).trans_eq (freeOUReferenceKernel_symm hs z x)
    have ha := mul_le_mul_of_nonneg_right (hS x z) (hPos ht z y)
    have hb := mul_le_mul_of_nonneg_left (hT z y) (hPos hs z x)
    have hc := mul_le_mul_of_nonneg_left (hUp ht z y)
      (mul_nonneg hC (freeOUReferenceKernel_pos hs x z).le)
    have hd := mul_le_mul_of_nonneg_right hsK
      (mul_nonneg hD (freeOUReferenceKernel_pos ht z y).le)
    dsimp only [f, g, m]
    nlinarith only [ha, hb, hc, hd]
  have h := integral_mono hf (hg.add hi) hMono
  change (∫ z, f z ∂pointSourceStandardGaussian) ≤
    (∫ z, g z + m z ∂pointSourceStandardGaussian) at h
  rw [integral_add hg hi] at h
  have hfEq : (∫ z, f z ∂pointSourceStandardGaussian) = K (s + t) x y :=
    integral_ouKilledReferenceKernel_mul hF hFB hs ht x y
  have hgEq : (∫ z, g z ∂pointSourceStandardGaussian) = K (s + t) y x := by
    simp_rw [g, mul_comm (K s _ x)]
    exact (integral_ouKilledReferenceKernel_mul hF hFB ht hs y x).trans (by rw [add_comm])
  have hmEq : (∫ z, m z ∂pointSourceStandardGaussian) = (C + D) * k (s + t) x y := by
    dsimp [m, k]
    rw [integral_const_mul, integral_freeOUReferenceKernel_mul hs ht]
  rwa [hfEq, hgEq, hmEq] at h

/-- The stationary killed OU kernel is symmetric for every positive lag.
The quadratic skew bound tends to zero under equal subdivision. -/
theorem ouKilledReferenceKernel_symm {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouKilledReferenceKernel F B t x y = ouKilledReferenceKernel F B t y x := by
  have hN (n : ℕ) {r : ℝ} (hr : 0 < r) (x y : ℝ) :
      ouKilledReferenceKernel F B ((n + 1 : ℕ) * r) x y ≤
        ouKilledReferenceKernel F B ((n + 1 : ℕ) * r) y x +
          (n + 1 : ℕ) * (B * r) ^ 2 * freeOUReferenceKernel ((n + 1 : ℕ) * r) x y := by
    induction n generalizing x y with
    | zero => simpa using ouKilledReferenceKernel_le_reverse_add_quadratic hF hFB hr x y
    | succ n ih =>
        have hn : 0 < ((n + 1 : ℕ) : ℝ) * r := by positivity
        have h := asymmetric_bound_add hF hFB hn hr
          (show 0 ≤ (n + 1 : ℕ) * (B * r) ^ 2 by positivity) (sq_nonneg (B * r))
          ih (ouKilledReferenceKernel_le_reverse_add_quadratic hF hFB hr) x y
        have he : ((n + 1 : ℕ) : ℝ) * r + r = ((n + 2 : ℕ) : ℝ) * r := by push_cast; ring
        have he' : ((n + 1 : ℕ) : ℝ) * (B * r) ^ 2 + (B * r) ^ 2 =
            ((n + 2 : ℕ) : ℝ) * (B * r) ^ 2 := by push_cast; ring
        rw [he, he'] at h
        exact h
  have hi (n : ℕ) (x y : ℝ) :
      ouKilledReferenceKernel F B t x y ≤ ouKilledReferenceKernel F B t y x +
        ((B * t) ^ 2 * freeOUReferenceKernel t x y) / ((n + 1 : ℕ) : ℝ) := by
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    let r := t / ((n + 1 : ℕ) : ℝ)
    have hr : 0 < r := div_pos ht hn
    have he : ((n + 1 : ℕ) : ℝ) * r = t := by dsimp [r]; field_simp
    have hc : ((n + 1 : ℕ) : ℝ) * (B * r) ^ 2 * freeOUReferenceKernel t x y =
        ((B * t) ^ 2 * freeOUReferenceKernel t x y) / ((n + 1 : ℕ) : ℝ) := by
      dsimp [r]
      field_simp
    simpa only [he, hc] using hN n hr x y
  have hle (x y : ℝ) : ouKilledReferenceKernel F B t x y ≤ ouKilledReferenceKernel F B t y x := by
    have hlim : Tendsto (fun n : ℕ =>
        ((B * t) ^ 2 * freeOUReferenceKernel t x y) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hh := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((B * t) ^ 2 * freeOUReferenceKernel t x y)
      simpa only [mul_zero, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul] using hh
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_const_nhds (x := ouKilledReferenceKernel F B t y x)).add hlim)
      (fun n => hi n x y)
  exact le_antisymm (hle x y) (hle y x)

end SBM
