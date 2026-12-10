import SBM.SelectionScreenFreeRestart
import SBM.SelectionInitialLocalization

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace SBM.SelectionTerminalScreenLocalization

open SBM SBM.SelectionPhysicalScreenPerturbation SBM.SelectionScreenPositiveResolvent
open SBM.SelectionSignedScreenKernelRestart SBM.SelectionScreenInitialEnvelope
open SBM.SelectionInitialLocalization SBM.SelectionPacking

private theorem bounded_free_kernel_integrable {G : ℝ → ℝ} (hG : Measurable G)
    {B t : ℝ} (hB : ∀ y, |G y| ≤ B) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => heatKernel t (x-y)*G y) := by
  have hm : Measurable (fun y => heatKernel t (x-y)*G y) :=
    ((continuous_heatKernel ht).measurable.comp (measurable_const.sub measurable_id)).mul hG
  refine ((integrable_heatKernel_sub ht x).mul_const B).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hB y) (heatKernel_nonneg _ _)

/-- The bounded perturbation is bounded by twice the free evolution of
the initial test on a sufficiently short interval. Iterating a
positive linear upper inequality keeps the actual Gaussian tails. -/
theorem physical_screen_le_free_short
    {q a ζ c tilt A T : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 ≤ tilt) (hA : 0 ≤ A)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ} {B : ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) (hG₀ : ∀ y, 0 ≤ G y) (hGb : ∀ y, |G y| ≤ B)
    (hSmall : (A*tilt*a⁻¹)*T ≤ 1)
    {s : ℝ} (hs : 0 < s) (hsT : s ≤ T) (x : ℝ) :
    H (s,x) ≤ 2*tilt*heatFlow G s x := by
  let M := A*tilt*a⁻¹
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 ≤ B := (abs_nonneg _).trans (hGb 0)
  have hBound (r : ℝ) (hr : 0 ≤ r) (y : ℝ) : |H (r,y)| ≤ M :=
    (screen_perturbation_abs_le_shift ha hζ htilt hA hH hr y).trans
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (add_pos_of_pos_of_nonneg ha hr) ha).mpr
        (le_add_of_nonneg_right hr)) (mul_nonneg hA htilt))
  have hNon (r y : ℝ) : 0 ≤ heatFlow G r y := heatFlow_nonneg_of_nonneg hG₀ r y
  have hLinear (r : ℝ) (hr : 0 < r) (y : ℝ) :
      (∫ z, finitePointSourceKilledHeatKernel V 0 r z y*G z) ≤ heatFlow G r y := by
    rw [heatFlow,if_pos hr]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_)
      (bounded_free_kernel_integrable hG hGb hr y) (ae_of_all _ fun z => ?_)
    · have h := (physical_kernelOn_domination hq.le hV le_rfl r z y).1
      rw [SelectionFiniteKernelComparison.kernelOn_eq le_rfl hr] at h
      exact mul_nonneg h (hG₀ z)
    · have h := (physical_kernelOn_domination hq.le hV le_rfl r z y).2
      rw [SelectionFiniteKernelComparison.kernelOn_eq le_rfl hr,sub_zero] at h
      exact mul_le_mul_of_nonneg_right h (hG₀ z)
  have hInd (n : ℕ) (r : ℝ) (hr : 0 < r) (hrT : r ≤ T) (y : ℝ) :
      H (r,y) ≤ 2*tilt*heatFlow G r y+M*(1/2:ℝ)^n := by
    induction n generalizing r y with
    | zero =>
      rw [pow_zero,mul_one]
      exact ((le_abs_self _).trans (hBound r hr.le y)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (hNon r y)))
    | succ n ih =>
      let U := 2*tilt*heatFlow G r y+M*(1/2:ℝ)^n
      have hU : 0 ≤ U := add_nonneg (mul_nonneg (by positivity) (hNon r y)) (by positivity)
      have hSource (u : ℝ) (hu : u ∈ Ioo 0 r) :
          (∫ z, finitePointSourceKilledHeatKernel V u r z y*H (u,z)^2) ≤ M*U := by
        let f (z : ℝ) := 2*tilt*heatFlow G u z+M*(1/2:ℝ)^n
        have hf : Measurable f := ((measurable_heatFlow_pair hG).comp
          (measurable_const.prodMk measurable_id)).const_mul (2*tilt) |>.add_const _
        have hl (z : ℝ) : H (u,z)^2 ≤ M*f z := by
          have hh := hH.nonneg u z
          have hb := (le_abs_self _).trans (hBound u hu.1.le z)
          rw [sq]
          exact mul_le_mul hb (ih u hu.1 (hu.2.le.trans hrT) z) hh hM
        have hfb (z : ℝ) : |f z| ≤ 2*tilt*B+M*(1/2:ℝ)^n := by
          have h₀ : 0 ≤ f z := add_nonneg (mul_nonneg (by positivity) (hNon u z)) (by positivity)
          rw [abs_of_nonneg h₀]
          exact add_le_add_right (mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (abs_heatFlow_le hG hGb u z)) (by positivity)) _
        have hc (z : ℝ) : finitePointSourceKilledHeatKernel V u r z y ∈
            Icc 0 (heatKernel (r-u) (y-z)) := by
          have h := physical_kernelOn_domination hq.le hV hu.1.le r z y
          rwa [SelectionFiniteKernelComparison.kernelOn_eq hu.1.le hu.2] at h
        have hMfb (z : ℝ) : |M*f z| ≤ M*(2*tilt*B+M*(1/2:ℝ)^n) := by
          rw [abs_mul,abs_of_nonneg hM]
          exact mul_le_mul_of_nonneg_left (hfb z) hM
        have hle : (∫ z, finitePointSourceKilledHeatKernel V u r z y*H (u,z)^2) ≤
            ∫ z, heatKernel (r-u) (y-z)*(M*f z) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_)
            (bounded_free_kernel_integrable (hf.const_mul M) hMfb (sub_pos.mpr hu.2) y)
            (ae_of_all _ fun z => ?_)
          · exact mul_nonneg (hc z).1 (sq_nonneg _)
          · exact mul_le_mul (hc z).2 (hl z) (sq_nonneg _) (heatKernel_nonneg _ _)
        have he : (∫ z, heatKernel (r-u) (y-z)*(M*f z)) = M*U := by
          have hFree : heatFlow (fun z => M*f z) (r-u) y =
              ∫ z, heatKernel (r-u) (y-z)*(M*f z) := by
            rw [heatFlow,if_pos (sub_pos.mpr hu.2)]
          rw [← hFree, heatFlow_const_mul]
          congr 1
          unfold f U
          have hm : Measurable (fun z => 2*tilt*heatFlow G u z) :=
            ((measurable_heatFlow_pair hG).comp
              ((measurable_const (a := u)).prodMk measurable_id)).const_mul (2*tilt)
          rw [heatFlow_add_bounded hm
            measurable_const (M := 2*tilt*B) (N := |M*(1/2:ℝ)^n|)
            (fun z => by
              rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*tilt)]
              exact mul_le_mul_of_nonneg_left (abs_heatFlow_le hG hGb u z) (by positivity))
            (fun _ => le_rfl),heatFlow_const_mul,heatFlow_const,
            heatFlow_semigroup hG hGb (sub_nonneg.mpr hu.2.le) hu.1.le,
            sub_add_cancel]
        exact hle.trans_eq he
      have hTime : (∫ u in Ioo 0 r, ∫ z, finitePointSourceKilledHeatKernel V u r z y*H (u,z)^2) ≤
          r*(M*U) := by
        have h₀ : 0 ≤ᵐ[volume.restrict (Ioo 0 r)]
            (fun u => ∫ z, finitePointSourceKilledHeatKernel V u r z y*H (u,z)^2) :=
          (ae_restrict_mem measurableSet_Ioo).mono fun u hu => integral_nonneg fun z =>
            mul_nonneg (by
              rw [← SelectionFiniteKernelComparison.kernelOn_eq hu.1.le hu.2]
              exact (physical_kernelOn_domination hq.le hV hu.1.le r z y).1) (sq_nonneg _)
        have hb : (fun u => ∫ z, finitePointSourceKilledHeatKernel V u r z y*H (u,z)^2)
            ≤ᵐ[volume.restrict (Ioo 0 r)] (fun _ => M*U) :=
          (ae_restrict_mem measurableSet_Ioo).mono fun u hu => hSource u hu
        refine (integral_mono_of_nonneg h₀ (integrable_const (M*U)) hb).trans_eq ?_
        rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioo,sub_zero,
          ENNReal.toReal_ofReal hr.le]
      rw [hH.mild r hr y]
      calc
        _ ≤ tilt*heatFlow G r y+(r*(M*U))/2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hLinear r hr y) htilt)
            (div_le_div_of_nonneg_right hTime (by norm_num))
        _ ≤ tilt*heatFlow G r y+U/2 := by
          have hh : r*M ≤ 1 := (mul_le_mul_of_nonneg_right hrT hM).trans
            (by simpa [M,mul_comm] using hSmall)
          have hM' := mul_le_mul_of_nonneg_right hh hU
          linarith only [hM']
        _ = _ := by dsimp [U]; rw [pow_succ]; ring
  have hLim : Tendsto (fun n : ℕ => 2*tilt*heatFlow G s x+M*(1/2:ℝ)^n) atTop
      (𝓝 (2*tilt*heatFlow G s x)) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num)).const_mul M
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add h
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hLim fun n => hInd n s hs hsT x

end SBM.SelectionTerminalScreenLocalization
