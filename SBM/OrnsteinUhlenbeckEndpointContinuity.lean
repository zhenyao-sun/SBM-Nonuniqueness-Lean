import SBM.OrnsteinUhlenbeckSeriesConcatenation
import Mathlib.Analysis.Normed.Group.FunctionSeries

open MeasureTheory Set
open scoped Nat

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- On a compact set of starting points, a positive-time free relative
kernel is bounded uniformly in its endpoint. -/
theorem freeOUReferenceKernel_le_compact_start {t R : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : |x| ≤ R) (y : ℝ) :
    freeOUReferenceKernel t x y ≤ heatKernel (ouVariance t) 0 / heatKernel 1 R := by
  rw [freeOUReferenceKernel_symm ht x y, freeOUReferenceKernel_eq_density, ouDensity]
  have hsq : x ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hk : heatKernel 1 R ≤ heatKernel 1 x := by
    simp only [heatKernel, if_pos zero_lt_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  calc
    _ ≤ heatKernel (ouVariance t) 0 / heatKernel 1 x :=
      div_le_div_of_nonneg_right (heatKernel_le_at_zero (ouVariance_pos ht) _) (heatKernel_nonneg _ _)
    _ ≤ _ :=
      div_le_div_of_nonneg_left (heatKernel_nonneg _ _) (heatKernel_pos zero_lt_one _) hk

private theorem continuous_ouKernelTerm_aux {A : ℝ → ℝ} (hA : Measurable A)
    {B : ℝ} (hB : 0 ≤ B) (hAB : ∀ z, A z ∈ Icc 0 B)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ => ouKernelTerm A n t p.1 p.2) := by
  induction n generalizing t with
  | zero => exact continuous_freeOUReferenceKernel ht
  | succ n ih =>
    let k := freeOUReferenceKernel
    let U : ℝ → ℝ → ℝ := fun t R => heatKernel (ouVariance t) 0 / heatKernel 1 R
    have hU (s R : ℝ) : 0 ≤ U s R :=
      div_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _)
    let f : (ℝ × ℝ) → ℝ → ℝ → ℝ := fun p r z =>
      k (t - r) p.1 z * A z * ouKernelTerm A n r z p.2
    let G : (ℝ × ℝ) → ℝ → ℝ := fun p r => ∫ z, f p r z ∂pointSourceStandardGaussian
    have hm (p : ℝ × ℝ) : Measurable (G p) := by
      have hk : Measurable (fun q : ℝ × ℝ => (t - q.1, p.1, q.2)) := by fun_prop
      have hj : Measurable (fun q : ℝ × ℝ => (q.1, q.2, p.2)) := by fun_prop
      have hInt : Measurable (fun q : ℝ × ℝ => f p q.1 q.2) := by
        change Measurable (fun q : ℝ × ℝ =>
          freeOUReferenceKernel (t - q.1) p.1 q.2 * A q.2 * ouKernelTerm A n q.1 q.2 p.2)
        exact ((measurable_freeOUReferenceKernel.comp hk).mul (hA.comp measurable_snd)).mul
          ((measurable_ouKernelTerm hA n).comp hj)
      exact hInt.stronglyMeasurable.integral_prod_right'.measurable
    have hp (R : ℝ) : ContinuousOn
        (fun p : ℝ × ℝ => ∫ r in Ioo 0 t, G p r) (Ioo (-R) R ×ˢ Ioo (-R) R) := by
      let m : ℝ → ℝ := fun r => (B * ((B * r) ^ n / n !)) * U t R
      have h₀ (p : ℝ × ℝ) (r : ℝ) (hr : r ∈ Ioo 0 t) (z : ℝ) : 0 ≤ f p r z :=
        mul_nonneg
          (mul_nonneg (freeOUReferenceKernel_pos (sub_pos.mpr hr.2) p.1 z).le (hAB z).1)
          (ouKernelTerm_bounds hA hB hAB n hr.1 z p.2).1
      have hib : IntegrableOn m (Ioo 0 t) := by
        apply (Continuous.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
        change Continuous (fun r : ℝ => (B * ((B * r) ^ n / n !)) * U t R)
        fun_prop
      refine continuousOn_of_dominated (bound := m) (fun p _ => (hm p).aestronglyMeasurable)
        (fun p hp => ?_) hib ?_
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => ?_)
        have hxp : |p.1| ≤ R := abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩
        rw [Real.norm_of_nonneg (integral_nonneg (h₀ p r hr))]
        change G p r ≤ m r
        exact (ouKernelTerm_integrand_bound hA hB hAB n hr p.1 p.2).2.2.trans
          (mul_le_mul_of_nonneg_left (freeOUReferenceKernel_le_compact_start ht hxp _)
            (mul_nonneg hB (div_nonneg (pow_nonneg (mul_nonneg hB hr.1.le) _) (by positivity))))
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => ?_)
        have htr : 0 < t - r := sub_pos.mpr hr.2
        let C : ℝ := (B * r) ^ n / (Nat.factorial n : ℝ)
        have hC : 0 ≤ C := div_nonneg (pow_nonneg (mul_nonneg hB hr.1.le) _) (by positivity)
        have hb : Integrable (fun _ : ℝ => (U (t - r) R * B) * (C * U r R))
            pointSourceStandardGaussian := integrable_const _
        refine continuousOn_of_dominated (F := fun p z => f p r z)
          (fun p _ => ?_) (fun p hp => ?_) hb ?_
        · have hk : Measurable (fun z : ℝ => (t - r, p.1, z)) := by fun_prop
          have hj : Measurable (fun z : ℝ => (r, z, p.2)) := by fun_prop
          apply Measurable.aestronglyMeasurable
          change Measurable (fun z =>
            freeOUReferenceKernel (t - r) p.1 z * A z * ouKernelTerm A n r z p.2)
          exact ((measurable_freeOUReferenceKernel.comp hk).mul hA).mul
            ((measurable_ouKernelTerm hA n).comp hj)
        · have hx : |p.1| ≤ R := abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩
          have hy : |p.2| ≤ R := abs_le.mpr ⟨hp.2.1.le, hp.2.2.le⟩
          exact ae_of_all _ fun z => by
            rw [Real.norm_of_nonneg (h₀ p r hr z)]
            have hf : k r z p.2 ≤ U r R :=
              (freeOUReferenceKernel_symm hr.1 z p.2).le.trans
                (freeOUReferenceKernel_le_compact_start hr.1 hy z)
            have hprev := ouKernelTerm_bounds hA hB hAB n hr.1 z p.2
            have hfirst : k (t - r) p.1 z * A z ≤ U (t - r) R * B :=
              mul_le_mul (freeOUReferenceKernel_le_compact_start htr hx z)
                (hAB z).2 (hAB z).1 (hU (t - r) R)
            exact mul_le_mul hfirst (hprev.2.trans (mul_le_mul_of_nonneg_left hf hC))
              hprev.1 (mul_nonneg (hU (t - r) R) hB)
        · exact ae_of_all _ fun z => by
            have ha : Continuous (fun p : ℝ × ℝ => (p.1, z)) :=
              continuous_fst.prodMk continuous_const
            have hd : Continuous (fun p : ℝ × ℝ => (z, p.2)) :=
              continuous_const.prodMk continuous_snd
            have hk : Continuous (fun p : ℝ × ℝ => freeOUReferenceKernel (t - r) p.1 z) :=
              Continuous.comp (f := fun p : ℝ × ℝ => (p.1, z))
                (g := fun p : ℝ × ℝ => freeOUReferenceKernel (t - r) p.1 p.2)
                (continuous_freeOUReferenceKernel htr) ha
            have hj : Continuous (fun p : ℝ × ℝ => ouKernelTerm A n r z p.2) :=
              Continuous.comp (f := fun p : ℝ × ℝ => (z, p.2))
                (g := fun p : ℝ × ℝ => ouKernelTerm A n r p.1 p.2) (ih hr.1) hd
            change ContinuousOn (fun p : ℝ × ℝ =>
              freeOUReferenceKernel (t - r) p.1 z * A z * ouKernelTerm A n r z p.2) _
            exact ((hk.mul (continuous_const (y := A z))).mul hj).continuousOn
    apply continuous_iff_continuousAt.mpr
    intro p
    let R := |p.1| + |p.2| + 1
    have hR₁ : |p.1| < R := by dsimp [R]; linarith [abs_nonneg p.2]
    have hR₂ : |p.2| < R := by dsimp [R]; linarith [abs_nonneg p.1]
    have hmem : p ∈ Ioo (-R) R ×ˢ Ioo (-R) R := ⟨abs_lt.mp hR₁, abs_lt.mp hR₂⟩
    exact ((hp R) p hmem).continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem)

/-- At every fixed positive lag the killed kernel is jointly continuous in
its two endpoints, even for a bounded measurable potential. -/
theorem continuous_ouKilledReferenceKernel {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ => ouKilledReferenceKernel F B t p.1 p.2) := by
  let A : ℝ → ℝ := fun z => B - F z
  have hA : Measurable A := measurable_const.sub hF
  have hB := (hFB 0).1.trans (hFB 0).2
  have hAB (z : ℝ) : A z ∈ Icc 0 B :=
    ⟨sub_nonneg.mpr (hFB z).2, sub_le_self _ (hFB z).1⟩
  have hOn (R : ℝ) : ContinuousOn (fun p : ℝ × ℝ => ∑' n, ouKernelTerm A n t p.1 p.2)
      (Ioo (-R) R ×ˢ Ioo (-R) R) := by
    let C := heatKernel (ouVariance t) 0 / heatKernel 1 R
    have hSum := (Real.summable_pow_div_factorial (B * t)).mul_right C
    refine continuousOn_tsum
      (fun n => (continuous_ouKernelTerm_aux hA hB hAB n ht).continuousOn) hSum
      (fun n p hp => ?_)
    obtain ⟨h₀, h₁⟩ := ouKernelTerm_bounds hA hB hAB n ht p.1 p.2
    rw [Real.norm_of_nonneg h₀]
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (freeOUReferenceKernel_le_compact_start ht (abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩) _)
      (by positivity))
  apply continuous_iff_continuousAt.mpr
  intro p
  let R := |p.1| + |p.2| + 1
  have hR₁ : |p.1| < R := by dsimp [R]; linarith [abs_nonneg p.2]
  have hR₂ : |p.2| < R := by dsimp [R]; linarith [abs_nonneg p.1]
  have hmem : p ∈ Ioo (-R) R ×ˢ Ioo (-R) R := ⟨abs_lt.mp hR₁, abs_lt.mp hR₂⟩
  exact continuousAt_const.mul
    (((hOn R) p hmem).continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem))

end SBM
