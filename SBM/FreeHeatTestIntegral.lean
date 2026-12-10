import SBM.AbsorptionClosedHeatRegularity
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set Filter
open scoped Topology

namespace SBM

private theorem heatFlow_test_spatial_derivatives {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M D E : ℝ} (hM : ∀ x, |φ x| ≤ M) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) (t : ℝ) :
    ContDiff ℝ 2 (heatFlow φ t) ∧
      deriv (heatFlow φ t) = heatFlow (deriv φ) t ∧
      deriv (deriv (heatFlow φ t)) = heatFlow (deriv (deriv φ)) t := by
  have hφ₁ : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  have hφ₂ : Continuous (deriv (deriv φ)) := (contDiff_one_iff_deriv.mp hφ₁).2
  have h1 (x : ℝ) := hasDerivAt_heatFlow_move_to_data hφ.continuous hφ₁.continuous.measurable
    (fun y => (hφ.differentiable (by norm_num) y).hasDerivAt) hM hD t x
  have h2 (x : ℝ) := hasDerivAt_heatFlow_move_to_data hφ₁.continuous hφ₂.measurable
    (fun y => (hφ₁.differentiable (by norm_num) y).hasDerivAt) hD hE t x
  have hd : deriv (heatFlow φ t) = heatFlow (deriv φ) t := funext fun x => (h1 x).deriv
  have hd₂ : deriv (heatFlow (deriv φ) t) = heatFlow (deriv (deriv φ)) t := funext fun x => (h2 x).deriv
  have hc₂ : Continuous (heatFlow (deriv (deriv φ)) t) := by
    by_cases ht : 0 ≤ t
    · exact (continuousOn_heatFlow_closed hφ₂ hE).comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨ht, mem_univ _⟩)
    · exact hφ₂.congr fun x => (show heatFlow (deriv (deriv φ)) t x = deriv (deriv φ) x from
        if_neg fun h : 0 < t => ht h.le).symm
  refine ⟨?_, hd, hd.symm ▸ hd₂⟩
  apply (contDiff_succ_iff_deriv (n := 1)).2
  refine ⟨fun x => (h1 x).differentiableAt, by norm_num, ?_⟩
  rw [hd, contDiff_one_iff_deriv, hd₂]
  exact ⟨fun x => (h2 x).differentiableAt, hc₂⟩

private theorem heatFlow_test_hasRightDeriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M D E : ℝ} (hM : ∀ x, |φ x| ≤ M) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivWithinAt (fun s => heatFlow φ s x) (heatFlow (deriv (deriv φ)) t x / 2) (Ici t) t := by
  obtain ⟨hs, hd, hd₂⟩ := heatFlow_test_spatial_derivatives hφ hM hD hE t
  have hφ₁ : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  have hφ₂ : Continuous (deriv (deriv φ)) := (contDiff_one_iff_deriv.mp hφ₁).2
  have hD' : ∀ y, |deriv (heatFlow φ t) y| ≤ D := by
    rw [hd]
    exact abs_heatFlow_le hφ₁.continuous.measurable hD t
  have hE' : ∀ y, |deriv (deriv (heatFlow φ t)) y| ≤ E := by
    rw [hd₂]
    exact abs_heatFlow_le hφ₂.measurable hE t
  have hlim := tendsto_heatFlow_initialDerivative hs (abs_heatFlow_le hφ.continuous.measurable hM t) hD' hE' x
  rw [hd₂] at hlim
  have hsub : Tendsto (fun r : ℝ => r - t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun r : ℝ => r - t) := by fun_prop
      simpa only [sub_self] using (hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    · exact (show ∀ᶠ r : ℝ in 𝓝[>] t, t < r from self_mem_nhdsWithin).mono fun r hr => sub_pos.mpr hr
  apply HasDerivWithinAt.Ici_of_Ioi
  apply (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi_self : t ∉ Ioi t)).mpr
  refine (hlim.comp hsub).congr' ((show ∀ᶠ r : ℝ in 𝓝[>] t, t < r from self_mem_nhdsWithin).mono fun r hr => ?_)
  change (heatFlow (heatFlow φ t) (r - t) x - heatFlow φ t x) / (r - t) = _
  rw [heatFlow_semigroup hφ.continuous.measurable hM (sub_nonneg.mpr hr.le) ht, sub_add_cancel]
  simp [slope_def_field]

/-- For a bounded classical spatial test, the free heat increment is
the time integral of its half-Laplacian, including the initial slice. -/
theorem heatFlow_eq_add_integral_generator {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M D E : ℝ} (hM : ∀ x, |φ x| ≤ M) (hD : ∀ x, |deriv φ x| ≤ D)
    (hE : ∀ x, |deriv (deriv φ) x| ≤ E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatFlow φ t x = φ x + ∫ s in 0..t, heatFlow (deriv (deriv φ)) s x / 2 := by
  have hφ₂ : Continuous (deriv (deriv φ)) :=
    (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hφ).2.2).2
  let g (s : ℝ) := heatFlow (deriv (deriv φ)) (max 0 s) x / 2
  have hg : Continuous g := by
    have hp : Continuous (fun s : ℝ => (max 0 s, x)) := (continuous_const.max continuous_id).prodMk continuous_const
    exact ((continuousOn_heatFlow_closed hφ₂ hE).comp_continuous hp
      (fun s => ⟨show 0 ≤ max 0 s from le_max_left _ _, mem_univ _⟩)).div_const 2
  have hFTC (s : ℝ) : HasDerivAt (fun r => φ x + ∫ v in 0..r, g v) (g s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
  have he : EqOn (fun s => heatFlow φ s x) (fun s => φ x + ∫ v in 0..s, g v) (Icc 0 t) := by
    apply eq_of_has_deriv_right_eq (f' := fun s => heatFlow (deriv (deriv φ)) s x / 2)
    · exact fun s hs => heatFlow_test_hasRightDeriv hφ hM hD hE hs.1 x
    · intro s hs
      simpa only [g, max_eq_right hs.1] using (hFTC s).hasDerivWithinAt (s := Ici s)
    · exact (continuousOn_heatFlow_closed hφ.continuous hM).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs.1, mem_univ _⟩)
    · exact (continuous_iff_continuousAt.mpr fun s => (hFTC s).continuousAt).continuousOn
    · simp [heatFlow]
  have h := he (right_mem_Icc.mpr ht)
  change heatFlow φ t x = φ x + ∫ v in 0..t, g v at h
  rw [h]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  simp only [g, max_eq_right hs.1]

end SBM
