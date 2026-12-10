import SBM.OrnsteinUhlenbeckPositiveVolterra

open MeasureTheory Set Filter
open scoped ENNReal Nat Topology

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private noncomputable def volterraCoeff (B : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (B * t) ^ n / (n ! : ℝ)

private theorem volterraCoeff_nonneg {B : ℝ} (hB : 0 ≤ B) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ volterraCoeff B n t := by unfold volterraCoeff; positivity

private theorem lintegral_volterraCoeff {B t : ℝ} (hB : 0 ≤ B) (ht : 0 < t) (n : ℕ) :
    (∫⁻ r in Ioo 0 t, ENNReal.ofReal (B * volterraCoeff B n r)) =
      ENNReal.ofReal (volterraCoeff B (n + 1) t) := by
  have hfun (r : ℝ) : B * volterraCoeff B n r = (B ^ (n + 1) / n !) * r ^ n := by
    simp only [volterraCoeff, mul_pow, pow_succ]
    ring
  have hi : IntegrableOn (fun r => B * volterraCoeff B n r) (Ioo 0 t) :=
    (Continuous.integrableOn_Icc (by unfold volterraCoeff; fun_prop)).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
      mul_nonneg hB (volterraCoeff_nonneg hB hr.1.le n))]
  simp_rw [hfun, integral_const_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le, integral_pow]
  simp only [volterraCoeff, zero_pow (Nat.succ_ne_zero n), sub_zero, mul_pow, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  congr 1
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

set_option maxHeartbeats 250000 in
/-- A subsolution of a nonnegative OU Volterra equation is bounded by its
solution when both are controlled by the free evolution of the initial
data on the time slab. The comparison uses factorial decay of the
iterated residual. -/
theorem ouNNVolterra_subsolution_le {A f : ℝ → ℝ≥0∞} (hA : Measurable A) (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ x, A x ≤ ENNReal.ofReal B)
    {u v : ℝ → ℝ → ℝ≥0∞}
    (hv : Measurable (fun p : ℝ × ℝ => v p.1 p.2))
    {T : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hfin : ∀ t ∈ Ioc 0 T, ∀ x, ouNNApply (ouNNFree t) f x ≠ ⊤)
    (hBound : ∀ t ∈ Ioc 0 T, ∀ x, u t x ≤ C * ouNNApply (ouNNFree t) f x)
    (huEq : ∀ t ∈ Ioc 0 T, ∀ x, u t x ≤ ouNNApply (ouNNFree t) f x + ouNNVolterra A u t x)
    (hvEq : ∀ t ∈ Ioc 0 T, ∀ x, v t x = ouNNApply (ouNNFree t) f x + ouNNVolterra A v t x)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : ℝ) : u t x ≤ v t x := by
  let P (r y : ℝ) := ouNNApply (ouNNFree r) f y
  let E (n : ℕ) (r y : ℝ) := ENNReal.ofReal (volterraCoeff B n r) * (C * P r y)
  have hmeasP : Measurable (fun p : ℝ × ℝ => P p.1 p.2) :=
    measurable_ouNNApply_param (f := fun _ => f) measurable_ouNNFree (hf.comp measurable_snd)
  have hmeasE (n : ℕ) : Measurable (fun p : ℝ × ℝ => E n p.1 p.2) :=
    ((show Measurable (volterraCoeff B n) by unfold volterraCoeff; fun_prop).ennreal_ofReal.comp
      measurable_fst).mul (measurable_const.mul hmeasP)
  have hComp (s r : ℝ) (hs : 0 < s) (hr : 0 < r) (y : ℝ) :
      ouNNApply (ouNNFree s) (P r) y = P (s + r) y :=
    ouNNApply_free_comp hf hs hr y
  have hstep (n : ℕ) (s : ℝ) (hs : 0 < s) (y : ℝ) :
      ouNNVolterra A (E n) s y ≤ E (n + 1) s y := by
    unfold ouNNVolterra
    calc
      (∫⁻ r in Ioo 0 s, ouNNApply (ouNNBonus A (ouNNFree (s - r))) (E n r) y) ≤
          (∫⁻ r in Ioo 0 s, ENNReal.ofReal (B * volterraCoeff B n r) * (C * P s y)) := by
        have hlt (r : ℝ) (hr : r ∈ Ioo 0 s) :
            ouNNApply (ouNNBonus A (ouNNFree (s - r))) (E n r) y ≤
              ENNReal.ofReal (B * volterraCoeff B n r) * (C * P s y) := by
          have htr := sub_pos.mpr hr.2
          have harg : Measurable (fun z : ℝ => (s - r, y, z)) :=
            measurable_const.prodMk (measurable_const.prodMk measurable_id)
          have hconst : Measurable (fun z : ℝ => ouNNFree (s - r) y z) := by
            change Measurable ((fun p : ℝ × ℝ × ℝ => ouNNFree p.1 p.2.1 p.2.2) ∘
              (fun z : ℝ => (s - r, y, z)))
            exact measurable_ouNNFree.comp harg
          have hargP : Measurable (fun z : ℝ => (r, z)) :=
            measurable_const.prodMk measurable_id
          have hPr : Measurable (P r) := by
            change Measurable ((fun p : ℝ × ℝ => P p.1 p.2) ∘ fun z : ℝ => (r, z))
            exact hmeasP.comp hargP
          have hm : Measurable (fun z : ℝ => ouNNFree (s - r) y z * P r z) :=
            Measurable.mul hconst hPr
          calc
            ouNNApply (ouNNBonus A (ouNNFree (s - r))) (E n r) y ≤
                ∫⁻ z, (ENNReal.ofReal (B * volterraCoeff B n r) * C) *
                      (ouNNFree (s - r) y z * P r z) ∂pointSourceStandardGaussian := by
              apply lintegral_mono
              intro z
              change ouNNFree (s - r) y z * A z *
                  (ENNReal.ofReal (volterraCoeff B n r) * (C * P r z)) ≤ _
              rw [ENNReal.ofReal_mul hB]
              calc
                _ ≤ (ouNNFree (s - r) y z * ENNReal.ofReal B) *
                    (ENNReal.ofReal (volterraCoeff B n r) * (C * P r z)) :=
                  mul_le_mul_right' (mul_le_mul_left' (hAB z) (ouNNFree (s - r) y z))
                    (ENNReal.ofReal (volterraCoeff B n r) * (C * P r z))
                _ = _ := by ac_rfl
            _ = _ := by
              rw [lintegral_const_mul _ hm, ← show ouNNApply (ouNNFree (s - r)) (P r) y =
                (∫⁻ z, ouNNFree (s - r) y z * P r z ∂pointSourceStandardGaussian) from rfl,
                hComp _ _ htr hr.1, sub_add_cancel, mul_assoc]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) s) measurableSet_Ioo]
          with r hr
        exact hlt r hr
      _ = _ := by
        rw [lintegral_mul_const _ ((show Measurable (fun r => B * volterraCoeff B n r) by
          unfold volterraCoeff; fun_prop).ennreal_ofReal), lintegral_volterraCoeff hB hs]
  have hAll (n : ℕ) (s : ℝ) (hs : s ∈ Ioc 0 T) (y : ℝ) : u s y ≤ v s y + E n s y := by
    induction n generalizing s y with
    | zero =>
      have he : E 0 s y = C * P s y := by simp [E, volterraCoeff]
      rw [he]
      exact (hBound s hs y).trans (le_add_self)
    | succ n ih =>
      calc
        u s y ≤ P s y + ouNNVolterra A u s y := huEq s hs y
        _ ≤ P s y + ouNNVolterra A (fun r z => v r z + E n r z) s y :=
          add_le_add_left (ouNNVolterra_mono fun r hr z => ih r ⟨hr.1, hr.2.le.trans hs.2⟩ z) _
        _ = v s y + ouNNVolterra A (E n) s y := by
          rw [ouNNVolterra_add hA hv, ← add_assoc, ← hvEq s hs y]
        _ ≤ v s y + E (n + 1) s y := add_le_add_left (hstep n s hs.1 y) _
  have hsum : Summable (fun n => volterraCoeff B n t) :=
    (NormedSpace.expSeries_div_hasSum_exp ℝ (B * t)).summable
  have hzero : Tendsto (fun n => ENNReal.ofReal (volterraCoeff B n t)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum.tendsto_atTop_zero
  have hzero' : Tendsto (fun n => E n t x) atTop (𝓝 0) := by
    have hb : C * P t x ≠ ⊤ := ENNReal.mul_ne_top hC (hfin t ht x)
    have h := ENNReal.Tendsto.mul_const hzero (Or.inr hb)
    simpa only [E, zero_mul] using h
  exact ge_of_tendsto (by simpa only [add_zero] using hzero'.const_add (v t x))
    (Eventually.of_forall fun n => hAll n t ht x)

/-- The positive stationary bonus solution, expressed as the accumulated
insertion series acting on the initial density. -/
noncomputable def ouNNBonusSolution (A : ℝ → ℝ) (f : ℝ → ℝ≥0∞) (t x : ℝ) : ℝ≥0∞ :=
  ∑' n, ouNNApply (ouNNTerm A n t) f x

theorem measurable_ouNNBonusSolution {A : ℝ → ℝ} (hA : Measurable A)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : ℝ × ℝ => ouNNBonusSolution A f p.1 p.2) :=
  Measurable.ennreal_tsum fun n =>
    measurable_ouNNApply_param (f := fun _ => f) (measurable_ouNNTerm hA n) (hf.comp measurable_snd)

set_option maxHeartbeats 350000 in
/-- The stationary bonus solution solves the positive Volterra equation. -/
theorem ouNNBonusSolution_mild {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (t x : ℝ) :
    ouNNBonusSolution A f t x = ouNNApply (ouNNFree t) f x +
      ouNNVolterra (fun z => ENNReal.ofReal (A z)) (ouNNBonusSolution A f) t x := by
  let D (z : ℝ) := ENNReal.ofReal (A z)
  let V (n : ℕ) (r y : ℝ) := ouNNApply (ouNNTerm A n r) f y
  have hD : Measurable D := hA.ennreal_ofReal
  have hv (n : ℕ) : Measurable (fun p : ℝ × ℝ => V n p.1 p.2) :=
    measurable_ouNNApply_param (f := fun _ => f) (measurable_ouNNTerm hA n) (hf.comp measurable_snd)
  have he (n : ℕ) : V (n + 1) t x = ouNNVolterra D (V n) t x := by
    let K (r : ℝ) := ouNNBonus D (ouNNFree (t - r))
    let J := ouNNTerm A n
    let fK : OUENNKernel := fun y _ => f y
    have hK : Measurable (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) := by
      have hm : Measurable (fun p : ℝ × ℝ × ℝ => (t - p.1, p.2.1, p.2.2)) := by fun_prop
      exact (measurable_ouNNFree.comp hm).mul (hD.comp measurable_snd.snd)
    have hJ := measurable_ouNNTerm hA n
    have hfK : Measurable (fun p : ℝ × ℝ => fK p.1 p.2) := hf.comp measurable_fst
    have h := ouNNComp_time_left (K := fun r => ouNNComp (K r) (J r))
      (Ioo 0 t) (measurable_ouNNComp_param hK hJ) hfK
    dsimp only [V]
    rw [ouNNTerm_succ hA hB hAB]
    change ouNNComp (ouNNTime (Ioo 0 t) (fun r => ouNNComp (K r) (J r))) fK x 0 =
      ouNNVolterra D (V n) t x
    rw [h]
    unfold ouNNTime ouNNVolterra
    apply lintegral_congr
    intro r
    change ouNNApply (ouNNComp (K r) (J r)) f x = ouNNApply (K r) (V n r) x
    exact ouNNApply_comp (hK.comp ((measurable_const (a := r)).prodMk measurable_id))
      (hJ.comp ((measurable_const (a := r)).prodMk measurable_id)) hf x
  have hsum_eq : (∑' n, V n t x) = V 0 t x + ∑' n, V (n + 1) t x :=
    tsum_eq_zero_add' ENNReal.summable
  change (∑' n, V n t x) = ouNNApply (ouNNFree t) f x + ouNNVolterra D (ouNNBonusSolution A f) t x
  rw [hsum_eq, show V 0 t x = ouNNApply (ouNNFree t) f x from rfl]
  congr 1
  have hsum : (∑' n, V (n + 1) t x) = ∑' n, ouNNVolterra D (V n) t x := tsum_congr he
  rw [hsum]
  change (∑' n, ∫⁻ r in Ioo 0 t, ouNNApply (ouNNBonus D (ouNNFree (t - r))) (V n r) x) =
    ∫⁻ r in Ioo 0 t, ouNNApply (ouNNBonus D (ouNNFree (t - r))) (ouNNBonusSolution A f r) x
  rw [← lintegral_tsum fun n => (measurable_ouNNVolterra_integrand hD (hv n) t x).aemeasurable]
  apply lintegral_congr
  intro r
  have harg : Measurable (fun z : ℝ => (r, z)) := measurable_const.prodMk measurable_id
  have hmr (n : ℕ) : Measurable (fun z => ouNNBonus D (ouNNFree (t - r)) x z * V n r z) :=
    ((measurable_free_bonus_slice hD t x).comp harg).mul ((hv n).comp harg)
  calc
    (∑' n, ouNNApply (ouNNBonus D (ouNNFree (t - r))) (V n r) x) =
        ∫⁻ z, ∑' n, ouNNBonus D (ouNNFree (t - r)) x z * V n r z ∂pointSourceStandardGaussian :=
      (lintegral_tsum fun n => (hmr n).aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro z
      exact ENNReal.tsum_mul_left

/-- Express the positive stationary bonus solution by removing the scalar
damping from the killed kernel. -/
theorem ouNNBonusSolution_eq_killed {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ouNNBonusSolution (fun z => B - F z) f t x =
      ENNReal.ofReal (Real.exp (B * t)) * ouNNApply (ouNNKilled F B t) f x := by
  let A (z : ℝ) := B - F z
  have hA : Measurable A := measurable_const.sub hF
  have hB := (hFB 0).1.trans (hFB 0).2
  have hAB (z : ℝ) : A z ∈ Icc 0 B :=
    ⟨sub_nonneg.mpr (hFB z).2, sub_le_self _ (hFB z).1⟩
  unfold ouNNBonusSolution ouNNApply
  rw [← lintegral_tsum]
  · have hm : Measurable (fun y => ouNNKilled F B t x y * f y) :=
      ((measurable_ouNNKilled hF hFB).comp (by fun_prop : Measurable (fun y : ℝ => (t, x, y)))).mul hf
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro y
    rw [ENNReal.tsum_mul_right]
    change (∑' n, ENNReal.ofReal (ouKernelTerm A n t x y)) * f y = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (ouKernelTerm_bounds hA hB hAB n ht x y).1)
      (summable_ouKernelTerm hA hB hAB ht x y), ← mul_assoc, ouNNKilled, ouKilledReferenceKernel,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
  · intro n
    exact (((measurable_ouNNTerm hA n).comp (by fun_prop :
      Measurable (fun y : ℝ => (t, x, y)))).mul hf).aemeasurable

end SBM
