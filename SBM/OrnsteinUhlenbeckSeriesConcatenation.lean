import SBM.OrnsteinUhlenbeckKernelCalculus

open MeasureTheory Set
open scoped ENNReal Nat

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- The nonnegative version of a free relative Gaussian kernel. -/
noncomputable def ouNNFree (t : ℝ) : OUENNKernel :=
  fun x y => ENNReal.ofReal (freeOUReferenceKernel t x y)

/-- The nonnegative version of one term in the bounded bonus series. -/
noncomputable def ouNNTerm (A : ℝ → ℝ) (n : ℕ) (t : ℝ) : OUENNKernel :=
  fun x y => ENNReal.ofReal (ouKernelTerm A n t x y)

theorem measurable_ouNNTerm {A : ℝ → ℝ} (hA : Measurable A) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ × ℝ => ouNNTerm A n p.1 p.2.1 p.2.2) :=
  (measurable_ouKernelTerm hA n).ennreal_ofReal

theorem measurable_ouNNFree :
    Measurable (fun p : ℝ × ℝ × ℝ => ouNNFree p.1 p.2.1 p.2.2) :=
  measurable_freeOUReferenceKernel.ennreal_ofReal

theorem ouNNFree_comp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ouNNComp (ouNNFree s) (ouNNFree t) = ouNNFree (s + t) := by
  funext x y
  change (∫⁻ z, ENNReal.ofReal (freeOUReferenceKernel s x z) *
    ENNReal.ofReal (freeOUReferenceKernel t z y) ∂pointSourceStandardGaussian) = _
  simp_rw [← ENNReal.ofReal_mul (freeOUReferenceKernel_pos hs x _).le]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_freeOUReferenceKernel_mul hs ht x y)
    (ae_of_all _ fun z => mul_nonneg (freeOUReferenceKernel_pos hs x z).le
      (freeOUReferenceKernel_pos ht z y).le), integral_freeOUReferenceKernel_mul hs ht]
  rfl

theorem ouKernelTerm_integrand_bound {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    (n : ℕ) {t r : ℝ} (hr : r ∈ Ioo 0 t) (x y : ℝ) :
    let g := fun z => freeOUReferenceKernel (t - r) x z * A z * ouKernelTerm A n r z y
    Integrable g pointSourceStandardGaussian ∧ (∀ z, 0 ≤ g z) ∧
      (∫ z, g z ∂pointSourceStandardGaussian) ≤
        (B * ((B * r) ^ n / n !)) * freeOUReferenceKernel t x y := by
  let g := fun z => freeOUReferenceKernel (t - r) x z * A z * ouKernelTerm A n r z y
  let C := B * ((B * r) ^ n / n !)
  let G := fun z => C * (freeOUReferenceKernel (t - r) x z * freeOUReferenceKernel r z y)
  change Integrable g pointSourceStandardGaussian ∧ (∀ z, 0 ≤ g z) ∧ _ ≤ _
  have htr : 0 < t - r := sub_pos.mpr hr.2
  have hG : Integrable G pointSourceStandardGaussian :=
    (integrable_freeOUReferenceKernel_mul htr hr.1 x y).const_mul C
  have hp (z : ℝ) : g z ∈ Icc 0 (G z) := by
    have hk := (freeOUReferenceKernel_pos htr x z).le
    have hAz := hAB z
    have hJ := ouKernelTerm_bounds hA hB hAB n hr.1 z y
    refine ⟨mul_nonneg (mul_nonneg hk hAz.1) hJ.1, ?_⟩
    calc
      _ ≤ (freeOUReferenceKernel (t - r) x z * B) *
          (((B * r) ^ n / n !) * freeOUReferenceKernel r z y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAz.2 hk) hJ.2 hJ.1 (mul_nonneg hk hB)
      _ = _ := by dsimp [G, C]; ring
  have hargK : Measurable (fun z : ℝ => (t - r, x, z)) := by fun_prop
  have hargJ : Measurable (fun z : ℝ => (r, z, y)) := by fun_prop
  have hm : Measurable g := by
    change Measurable (fun z => freeOUReferenceKernel (t - r) x z * A z * ouKernelTerm A n r z y)
    exact ((measurable_freeOUReferenceKernel.comp hargK).mul hA).mul
      ((measurable_ouKernelTerm hA n).comp hargJ)
  have hi := hG.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (hp z).1]
    exact (hp z).2)
  refine ⟨hi, fun z => (hp z).1, ?_⟩
  calc
    _ ≤ ∫ z, G z ∂pointSourceStandardGaussian := integral_mono hi hG fun z => (hp z).2
    _ = _ := by dsimp [G]; rw [integral_const_mul, integral_freeOUReferenceKernel_mul htr hr.1,
      sub_add_cancel]

theorem ouNNTerm_succ {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B) (n : ℕ) (t : ℝ) :
    ouNNTerm A (n + 1) t =
      ouNNTime (Ioo 0 t) (fun r =>
        ouNNComp (ouNNBonus (fun z => ENNReal.ofReal (A z)) (ouNNFree (t - r))) (ouNNTerm A n r)) := by
  funext x y
  let g : ℝ × ℝ → ℝ := fun p =>
    freeOUReferenceKernel (t - p.1) x p.2 * A p.2 * ouKernelTerm A n p.1 p.2 y
  let m : ℝ → ℝ := fun r => (B * ((B * r) ^ n / n !)) * freeOUReferenceKernel t x y
  have hm : IntegrableOn m (Ioo 0 t) :=
    (Continuous.integrableOn_Icc (show Continuous m by dsimp [m]; fun_prop)).mono_set Ioo_subset_Icc_self
  have hg : Measurable g := by
    have hargK : Measurable (fun p : ℝ × ℝ => (t - p.1, x, p.2)) := by fun_prop
    have hargJ : Measurable (fun p : ℝ × ℝ => (p.1, p.2, y)) := by fun_prop
    change Measurable (fun p : ℝ × ℝ =>
      freeOUReferenceKernel (t - p.1) x p.2 * A p.2 * ouKernelTerm A n p.1 p.2 y)
    exact ((measurable_freeOUReferenceKernel.comp hargK).mul (hA.comp measurable_snd)).mul
      ((measurable_ouKernelTerm hA n).comp hargJ)
  have hi : IntegrableOn (fun r => ∫ z, g (r, z) ∂pointSourceStandardGaussian) (Ioo 0 t) :=
    hm.mono' hg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => by
        obtain ⟨_, hpos, hbound⟩ := ouKernelTerm_integrand_bound hA hB hAB n hr x y
        rw [Real.norm_of_nonneg (integral_nonneg hpos)]
        exact hbound))
  change ENNReal.ofReal (∫ r in Ioo 0 t, ∫ z, g (r, z) ∂pointSourceStandardGaussian) = _
  rw [ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).mpr
    (ae_of_all _ fun r hr => integral_nonneg (ouKernelTerm_integrand_bound hA hB hAB n hr x y).2.1))]
  apply lintegral_congr_ae
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => ?_)
  obtain ⟨hj, hp, _⟩ := ouKernelTerm_integrand_bound hA hB hAB n hr x y
  change ENNReal.ofReal (∫ z, g (r, z) ∂pointSourceStandardGaussian) = _
  rw [ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ hp)]
  apply lintegral_congr
  intro z
  simp only [ouNNBonus, ouNNFree, ouNNTerm,
    ENNReal.ofReal_mul (mul_nonneg (freeOUReferenceKernel_pos (sub_pos.mpr hr.2) x z).le (hAB z).1),
    ENNReal.ofReal_mul (freeOUReferenceKernel_pos (sub_pos.mpr hr.2) x z).le]

private theorem measurable_time_shift {K : ℝ → OUENNKernel}
    (hK : Measurable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2))
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × ℝ × ℝ => K (f p.1) p.2.1 p.2.2) :=
  hK.comp ((hf.comp measurable_fst).prodMk measurable_snd)

private theorem measurable_kernel_at {K : ℝ → OUENNKernel}
    (hK : Measurable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2)) (t : ℝ) :
    Measurable (fun p : ℝ × ℝ => K t p.1 p.2) :=
  hK.comp ((measurable_const (a := t)).prodMk measurable_id)

private theorem measurable_constant_kernel {K : OUENNKernel}
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2)) :
    Measurable (fun p : ℝ × ℝ × ℝ => K p.2.1 p.2.2) := hK.comp measurable_snd

private theorem measurable_bonus_free {A : ℝ → ℝ} (hA : Measurable A) (t : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ =>
      ouNNBonus (fun z => ENNReal.ofReal (A z)) (ouNNFree (t - p.1)) p.2.1 p.2.2) :=
  (measurable_time_shift measurable_ouNNFree (measurable_const.sub measurable_id)).mul
    ((hA.ennreal_ofReal).comp measurable_snd.snd)

/-- At a cut through the ordered insertion times, every term splits into
the finite sum of all ways of allocating insertions to the two intervals. -/
theorem ouNNTerm_concatenate {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    (n : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ouNNTerm A n (t + s) = ∑ p ∈ Finset.antidiagonal n,
      ouNNComp (ouNNTerm A p.1 t) (ouNNTerm A p.2 s) := by
  induction n generalizing t s with
  | zero =>
      change ouNNFree (t + s) = _
      simpa only [Finset.antidiagonal_zero, Finset.sum_singleton, ouNNTerm, ouKernelTerm] using
        (ouNNFree_comp ht hs).symm
  | succ n ih =>
    let a := fun z => ENNReal.ofReal (A z)
    let D := fun (u r : ℝ) => ouNNBonus a (ouNNFree (u - r))
    let J := ouNNTerm A
    have hD (u : ℝ) : Measurable (fun p : ℝ × ℝ × ℝ => D u p.1 p.2.1 p.2.2) :=
      measurable_bonus_free hA u
    have hJ (i : ℕ) : Measurable (fun p : ℝ × ℝ × ℝ => J i p.1 p.2.1 p.2.2) :=
      measurable_ouNNTerm hA i
    have hcomp (u : ℝ) (i : ℕ) : Measurable (fun p : ℝ × ℝ × ℝ =>
        ouNNComp (D u p.1) (J i p.1) p.2.1 p.2.2) :=
      measurable_ouNNComp_param (hD u) (hJ i)
    have hRec (i : ℕ) (u : ℝ) : J (i + 1) u =
        ouNNTime (Ioo 0 u) (fun r => ouNNComp (D u r) (J i r)) :=
      ouNNTerm_succ hA hB hAB i u
    have hBefore : ouNNTime (Ioo 0 s) (fun r => ouNNComp (D (t + s) r) (J n r)) =
        ouNNComp (ouNNFree t) (J (n + 1) s) := by
      rw [hRec n s,
        ouNNComp_time_right (Ioo 0 s) (measurable_kernel_at measurable_ouNNFree t) (hcomp s n)]
      apply ouNNTime_congr measurableSet_Ioo
      intro r hr
      have hsr : 0 < s - r := sub_pos.mpr hr.2
      dsimp only [D]
      rw [show t + s - r = t + (s - r) by ring, ← ouNNFree_comp ht hsr,
        ouNNComp_bonus_right a (measurable_kernel_at measurable_ouNNFree t)
          (measurable_kernel_at measurable_ouNNFree (s - r))]
      exact ouNNComp_assoc (measurable_kernel_at measurable_ouNNFree t)
        (measurable_kernel_at (hD s) r) (measurable_kernel_at (hJ n) r)
    have hAfter : ouNNTime (Ioo s (t + s)) (fun r => ouNNComp (D (t + s) r) (J n r)) =
        ∑ p ∈ Finset.antidiagonal n, ouNNComp (J (p.1 + 1) t) (J p.2 s) := by
      have he : ouNNTime (Ioo s (t + s)) (fun r => ouNNComp (D (t + s) r) (J n r)) =
          ouNNTime (Ioo 0 t) (fun r => ouNNComp (D t r) (J n (r + s))) := by
        funext x y
        unfold ouNNTime
        rw [ou_lintegral_Ioo_translate s t]
        apply lintegral_congr
        intro r
        dsimp only [D]
        rw [show t + s - (s + r) = t - r by ring, add_comm s r]
      rw [he]
      have he' : ouNNTime (Ioo 0 t) (fun r => ouNNComp (D t r) (J n (r + s))) =
          ouNNTime (Ioo 0 t) (fun r => ∑ p ∈ Finset.antidiagonal n,
            ouNNComp (ouNNComp (D t r) (J p.1 r)) (J p.2 s)) := by
        apply ouNNTime_congr measurableSet_Ioo
        intro r hr
        have hi : J n (r + s) = ∑ p ∈ Finset.antidiagonal n,
            ouNNComp (J p.1 r) (J p.2 s) := ih hr.1 hs
        rw [hi, ouNNComp_finset_sum_right _
          (measurable_kernel_at (hD t) r)]
        · apply Finset.sum_congr rfl
          intro p _
          exact (ouNNComp_assoc (measurable_kernel_at (hD t) r)
            (measurable_kernel_at (hJ p.1) r) (measurable_kernel_at (hJ p.2) s)).symm
        · intro p _
          exact measurable_kernel_at (K := fun r => ouNNComp (J p.1 r) (J p.2 s))
            (measurable_ouNNComp_param (K := J p.1) (L := fun _ : ℝ => J p.2 s) (hJ p.1)
              (measurable_constant_kernel (measurable_kernel_at (hJ p.2) s))) r
      rw [he', ouNNTime_finset_sum]
      · apply Finset.sum_congr rfl
        intro p _
        rw [hRec p.1 t,
          ouNNComp_time_left _ (hcomp t p.1) (measurable_kernel_at (hJ p.2) s)]
      · intro p _
        exact measurable_ouNNComp_param
          (K := fun r => ouNNComp (D t r) (J p.1 r)) (L := fun _ : ℝ => J p.2 s)
          (hcomp t p.1) (measurable_constant_kernel (measurable_kernel_at (hJ p.2) s))
    rw [Finset.Nat.sum_antidiagonal_succ, ouNNTerm_succ hA hB hAB n (t + s)]
    have hSplit : ouNNTime (Ioo 0 (t + s)) (fun r => ouNNComp (D (t + s) r) (J n r)) =
        ouNNTime (Ioo 0 s) (fun r => ouNNComp (D (t + s) r) (J n r)) +
        ouNNTime (Ioo s (t + s)) (fun r => ouNNComp (D (t + s) r) (J n r)) := by
      funext x y
      exact ou_lintegral_Ioo_split hs ht _
    change ouNNTime (Ioo 0 (t + s)) (fun r => ouNNComp (D (t + s) r) (J n r)) = _
    rw [hSplit, hBefore, hAfter]
    rfl

private theorem ennreal_tsum_antidiagonal (f : ℕ × ℕ → ℝ≥0∞) :
    (∑' p : ℕ × ℕ, f p) = ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, f p := by
  rw [← Finset.sigmaAntidiagonalEquivProd.tsum_eq f]
  change (∑' p : (Σ n : ℕ, {x // x ∈ Finset.antidiagonal n}), f p.2.val) = _
  rw [ENNReal.tsum_sigma (fun n (p : {x // x ∈ Finset.antidiagonal n}) => f p.val)]
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  exact Finset.sum_attach (Finset.antidiagonal n) f

private theorem ouNNTerm_tsum_comp {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : ℝ) :
    ouNNComp (fun x y => ∑' n, ouNNTerm A n t x y)
        (fun x y => ∑' n, ouNNTerm A n s x y) x y =
      ∑' n, ouNNTerm A n (t + s) x y := by
  rw [ouNNComp_tsum _ _ (fun n => measurable_kernel_at (measurable_ouNNTerm hA n) t)
    (fun n => measurable_kernel_at (measurable_ouNNTerm hA n) s), ennreal_tsum_antidiagonal]
  apply tsum_congr
  intro n
  simpa only [Finset.sum_apply] using congrFun (congrFun
    (ouNNTerm_concatenate hA hB hAB n ht hs) x) y |>.symm

/-- The nonnegative version of the bounded-killing relative kernel. -/
noncomputable def ouNNKilled (F : ℝ → ℝ) (B t : ℝ) : OUENNKernel :=
  fun x y => ENNReal.ofReal (ouKilledReferenceKernel F B t x y)

theorem measurable_ouNNKilled {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) :
    Measurable (fun p : ℝ × ℝ × ℝ => ouNNKilled F B p.1 p.2.1 p.2.2) :=
  (measurable_ouKilledReferenceKernel hF hFB).ennreal_ofReal

theorem ouNNKilled_comp {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ouNNComp (ouNNKilled F B t) (ouNNKilled F B s) = ouNNKilled F B (t + s) := by
  let A : ℝ → ℝ := fun z => B - F z
  have hA : Measurable A := measurable_const.sub hF
  have hB := (hFB 0).1.trans (hFB 0).2
  have hAB (z : ℝ) : A z ∈ Icc 0 B :=
    ⟨sub_nonneg.mpr (hFB z).2, sub_le_self _ (hFB z).1⟩
  let c : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-(B * r)))
  let J : ℝ → OUENNKernel := fun r x y => ∑' n, ouNNTerm A n r x y
  have he {r : ℝ} (hr : 0 < r) (x y : ℝ) : ouNNKilled F B r x y = c r * J r x y := by
    unfold ouNNKilled ouKilledReferenceKernel
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_tsum_of_nonneg (fun n => (ouKernelTerm_bounds hA hB hAB n hr x y).1)
        (summable_ouKernelTerm hA hB hAB hr x y)]
    rfl
  have hc : c (t + s) = c t * c s := by
    unfold c
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  funext x y
  have hmK : Measurable (fun z => J t x z) := by
    have harg : Measurable (fun z : ℝ => (t, x, z)) := by fun_prop
    exact Measurable.ennreal_tsum fun n => (measurable_ouNNTerm hA n).comp harg
  have hmL : Measurable (fun z => J s z y) := by
    have harg : Measurable (fun z : ℝ => (s, z, y)) := by fun_prop
    exact Measurable.ennreal_tsum fun n => (measurable_ouNNTerm hA n).comp harg
  calc
    _ = ∫⁻ z, (c t * c s) * (J t x z * J s z y) ∂pointSourceStandardGaussian := by
      unfold ouNNComp
      apply lintegral_congr
      intro z
      rw [he ht, he hs]
      ac_rfl
    _ = (c t * c s) * ouNNComp (J t) (J s) x y :=
      lintegral_const_mul _ (hmK.mul hmL)
    _ = _ := by
      rw [he (add_pos ht hs), hc]
      congr 1
      exact ouNNTerm_tsum_comp hA hB hAB ht hs x y

/-- The Chapman–Kolmogorov law for the constructed OU kernel with an
arbitrary bounded nonnegative measurable stationary killing potential. -/
theorem integral_ouKilledReferenceKernel_mul {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : ℝ) :
    (∫ z, ouKilledReferenceKernel F B t x z * ouKilledReferenceKernel F B s z y
      ∂pointSourceStandardGaussian) = ouKilledReferenceKernel F B (t + s) x y := by
  let g : ℝ → ℝ := fun z => ouKilledReferenceKernel F B t x z * ouKilledReferenceKernel F B s z y
  have hpos {r : ℝ} (hr : 0 < r) (w z : ℝ) : 0 ≤ ouKilledReferenceKernel F B r w z :=
    (mul_nonneg (Real.exp_pos _).le (freeOUReferenceKernel_pos hr w z).le).trans
      (ouKilledReferenceKernel_bounds hF hFB hr w z).1
  have hargK : Measurable (fun z : ℝ => (t, x, z)) := by fun_prop
  have hargL : Measurable (fun z : ℝ => (s, z, y)) := by fun_prop
  have hg : Measurable g := by
    change Measurable (fun z => ouKilledReferenceKernel F B t x z * ouKilledReferenceKernel F B s z y)
    have hm := measurable_ouKilledReferenceKernel hF hFB
    exact (Measurable.comp
      (g := fun p : ℝ × ℝ × ℝ => ouKilledReferenceKernel F B p.1 p.2.1 p.2.2)
      (f := fun z : ℝ => (t, x, z)) hm hargK).mul
      (Measurable.comp
        (g := fun p : ℝ × ℝ × ℝ => ouKilledReferenceKernel F B p.1 p.2.1 p.2.2)
        (f := fun z : ℝ => (s, z, y)) hm hargL)
  have hg₀ (z : ℝ) : 0 ≤ g z := mul_nonneg (hpos ht x z) (hpos hs z y)
  have hi := (integrable_freeOUReferenceKernel_mul ht hs x y).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hg₀ z)]
      exact mul_le_mul (ouKilledReferenceKernel_bounds hF hFB ht x z).2
        (ouKilledReferenceKernel_bounds hF hFB hs z y).2 (hpos hs z y)
        (freeOUReferenceKernel_pos ht x z).le)
  have he := congrFun (congrFun (ouNNKilled_comp hF hFB ht hs) x) y
  have hform : ENNReal.ofReal (∫ z, g z ∂pointSourceStandardGaussian) =
      ouNNComp (ouNNKilled F B t) (ouNNKilled F B s) x y := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg₀)]
    unfold ouNNComp ouNNKilled
    apply lintegral_congr
    intro z
    dsimp only [g]
    rw [ENNReal.ofReal_mul (hpos ht x z)]
  rw [← hform] at he
  simpa only [ouNNKilled, ENNReal.toReal_ofReal (integral_nonneg hg₀),
    ENNReal.toReal_ofReal (hpos (add_pos ht hs) x y)] using congrArg ENNReal.toReal he

end SBM
