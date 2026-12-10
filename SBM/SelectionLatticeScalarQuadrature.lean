import SBM.SelectionLatticeScalarGrid
import Mathlib.MeasureTheory.Integral.Prod

namespace SBM.SelectionLatticeScalarGrid

open MeasureTheory Filter Finset Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Bounded weighted time-cell integrals converge in expectation to the
joint time--probability integral. The density may be discontinuous in time. -/
theorem expected_grid_quadrature {T L D : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (q w : ℝ → Ω → ℝ) (hq : Measurable (Function.uncurry q))
    (hw : Measurable (Function.uncurry w))
    (hwc : ∀ᵐ ω ∂P, ContinuousOn (fun t => w t ω) (Icc 0 T))
    (hwB : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, |w t ω| ≤ L)
    (hqB : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioc 0 T), |q t ω| ≤ D) :
    Tendsto (fun n => ∫ ω, ∑ i ∈ range (n + 1), w (grid T n i) ω *
      (∫ s in Ioc (grid T n i) (grid T n (i + 1)), q s ω) ∂P) atTop
      (𝓝 (∫ s in Ioc 0 T, ∫ ω, w s ω * q s ω ∂P)) := by
  let Q (n : ℕ) (ω : Ω) := ∑ i ∈ range (n + 1), w (grid T n i) ω *
    ∫ s in Ioc (grid T n i) (grid T n (i + 1)), q s ω
  let μ := volume.restrict (Ioc 0 T)
  have hq' : Measurable (fun z : Ω × ℝ => q z.2 z.1) := hq.comp measurable_swap
  have hQm (n : ℕ) : Measurable (Q n) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (hw.comp (measurable_const.prodMk measurable_id)).mul
      ((hq'.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc (grid T n i) (grid T n (i + 1))))).measurable)
  have hB : ∀ᵐ ω ∂P, ∀ᵐ t ∂μ, |w t ω * q t ω| ≤ L * D := by
    filter_upwards [hwB, hqB] with ω hw' hq'
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hq'] with t ht hqt
    rw [abs_mul]
    exact mul_le_mul (hw' t (Ioc_subset_Icc_self ht)) hqt (abs_nonneg _) hL
  have hInt : Integrable (fun z : Ω × ℝ => w z.2 z.1 * q z.2 z.1) (P.prod μ) := by
    have hM : Measurable (fun z : Ω × ℝ => w z.2 z.1 * q z.2 z.1) :=
      (hw.comp measurable_swap).mul hq'
    refine (integrable_const (L * D)).mono' hM.aestronglyMeasurable ?_
    have hs : MeasurableSet {z : Ω × ℝ | |w z.2 z.1 * q z.2 z.1| ≤ L * D} :=
      measurableSet_le hM.abs measurable_const
    simpa only [Real.norm_eq_abs] using (Measure.ae_prod_iff_ae_ae hs).mpr hB
  have hb (n : ℕ) : ∀ᵐ ω ∂P, ‖Q n ω‖ ≤ L * D * T := by
    filter_upwards [hwB, hqB] with ω hw' hq'
    rw [Real.norm_eq_abs]
    dsimp only [Q]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (show (∑ i ∈ range (n + 1), |w (grid T n i) ω *
        ∫ r in Ioc (grid T n i) (grid T n (i + 1)), q r ω|) ≤ L * D * T from ?_)
    calc
      _ ≤ ∑ i ∈ range (n + 1), L * D * (grid T n (i + 1) - grid T n i) :=
        sum_le_sum fun i hi => ?_
      _ = _ := ?_
    · have hi' := mem_range.mp hi
      let s := grid T n i
      let t := grid T n (i + 1)
      have hs : s ∈ Icc 0 T := grid_mem hT n hi'.le
      have ht : t ∈ Icc 0 T := grid_mem hT n hi'
      have hst : s ≤ t := grid_mono hT n (Nat.le_succ _)
      have hqm : Measurable (fun r => q r ω) := hq.comp (measurable_id.prodMk measurable_const)
      let ν := volume.restrict (Ioc s t)
      have hqb : ∀ᵐ r ∂ν, |q r ω| ≤ D :=
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs.1 ht.2) hq'
      have hqi : Integrable (fun r => q r ω) ν :=
        (integrable_const D).mono' hqm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hqb)
      have hmass : (∫ _ : ℝ, D ∂ν) = D * (t - s) := by
        simp [ν, measureReal_def, Real.volume_Ioc, sub_nonneg.mpr hst, mul_comm]
      have hlim := abs_integral_le_integral_abs.trans (integral_mono_ae hqi.abs (integrable_const D) hqb)
      rw [hmass] at hlim
      change |w s ω * ∫ r in Ioc s t, q r ω| ≤ L * D * (t - s)
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hw' s hs) hlim (abs_nonneg _) hL
    · simp only [← mul_sum, Finset.sum_range_sub (grid T n), grid_end, grid_zero, sub_zero]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Q n ω) atTop
      (𝓝 (∫ s in Ioc 0 T, w s ω * q s ω)) := by
    filter_upwards [hwc, hqB, hInt.prod_right_ae] with ω hc hq' hWQ
    have hqm : Measurable (fun r => q r ω) := hq.comp (measurable_id.prodMk measurable_const)
    have hqi : Integrable (fun r => q r ω) μ :=
      (integrable_const D).mono' hqm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hq')
    exact grid_quadrature hT hqi hWQ hc
  have H := tendsto_integral_of_dominated_convergence (fun _ => L * D * T)
    (fun n => (hQm n).aestronglyMeasurable) (integrable_const _) hb hlim
  rw [integral_integral_swap hInt] at H
  exact H

end SBM.SelectionLatticeScalarGrid
