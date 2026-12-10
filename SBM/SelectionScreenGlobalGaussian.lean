import SBM.SelectionScreenFreeMild
import SBM.SelectionInitialLocalization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter
open scoped Topology

namespace SBM.SelectionScreenGlobalGaussian

open SBM SBM.SelectionPhysicalScreenPerturbation SBM.SelectionSignedScreenKernelRestart
open SBM.SelectionScreenFreeMild SBM.SelectionInitialLocalization

private theorem integral_exp_rate {M s : ℝ} (hs : 0 ≤ s) :
    (∫ r in Ioo 0 s, M*Real.exp (M*r)) = Real.exp (M*s)-1 := by
  have hd (r : ℝ) : HasDerivAt (fun v : ℝ => Real.exp (M*v)) (M*Real.exp (M*r)) r := by
    simpa [mul_comm] using (Real.hasDerivAt_exp (M*r)).comp r
      ((hasDerivAt_id r).const_mul M)
  have hi : IntervalIntegrable (fun r : ℝ => M*Real.exp (M*r)) volume 0 s :=
    (by fun_prop : Continuous (fun r : ℝ => M*Real.exp (M*r))).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi
  simpa only [intervalIntegral.integral_of_le hs,integral_Ioc_eq_integral_Ioo,mul_zero,Real.exp_zero] using h

/-- The actual nonnegative screen perturbation stays spatially localized
on every finite interval. The scalar growth factor handles the positive
quadratic source without imposing a smallness condition on the time horizon. -/
theorem physical_screen_le_exp_free {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A B : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) (hG₀ : ∀ y, 0 ≤ G y) (hGb : ∀ y, |G y| ≤ B)
    {s : ℝ} (hs : 0 < s) (x : ℝ) :
    H (s,x) ≤ Real.exp ((A*tilt*a⁻¹)*s) * (tilt*heatFlow G s x) := by
  let M := A*tilt*a⁻¹
  let f (z : ℝ) := tilt*G z
  let L := tilt*B
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL : 0 ≤ L := mul_nonneg htilt.le ((abs_nonneg _).trans (hGb 0))
  have hf : Measurable f := hG.const_mul tilt
  have hf₀ (z : ℝ) : 0 ≤ f z := mul_nonneg htilt.le (hG₀ z)
  have hfb (z : ℝ) : |f z| ≤ L := by
    dsimp [f,L]
    rw [abs_mul,abs_of_nonneg htilt.le]
    exact mul_le_mul_of_nonneg_left (hGb z) htilt.le
  have hBound (r : ℝ) (hr : 0 ≤ r) (z : ℝ) : |H (r,z)| ≤ M :=
    (screen_perturbation_abs_le_shift ha hζ htilt.le hA hH hr z).trans
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (add_pos_of_pos_of_nonneg ha hr) ha).mpr
        (le_add_of_nonneg_right hr)) (mul_nonneg hA htilt.le))
  have hFree (r : ℝ) (hr : 0 < r) (y : ℝ) :
      H (r,y) ≤ heatFlow f r y+
        ∫ u in Ioo 0 r, heatFlow (fun z => H (u,z)^2/2) (r-u) y := by
    rw [physical_screen_free_mild W hq ha hζ htilt hA hV hH hG hr y]
    have hpos : 0 ≤ heatDuhamel (fun p => V p*H p) 0 r y := by
      exact setIntegral_nonneg measurableSet_Ioo fun u hu =>
        heatFlow_nonneg_of_nonneg (fun z => mul_nonneg (hV.2.1 u hu.1 z).1 (hH.nonneg u z)) _ _
    exact sub_le_self _ hpos
  have hInd (n : ℕ) (r : ℝ) (hr : 0 < r) (y : ℝ) :
      H (r,y) ≤ Real.exp (M*r)*(heatFlow f r y+M*(1/2:ℝ)^n) := by
    induction n generalizing r y with
    | zero =>
      simp only [pow_zero,mul_one]
      exact ((le_abs_self _).trans (hBound r hr.le y)).trans
        ((le_add_of_nonneg_left (heatFlow_nonneg_of_nonneg hf₀ r y)).trans
          (le_mul_of_one_le_left (add_nonneg (heatFlow_nonneg_of_nonneg hf₀ r y) hM)
            (Real.one_le_exp (mul_nonneg hM hr.le))))
    | succ n ih =>
      let J := heatFlow f r y+M*(1/2:ℝ)^n
      have hJ : 0 ≤ J := add_nonneg (heatFlow_nonneg_of_nonneg hf₀ r y) (by positivity)
      have hSource (u : ℝ) (hu : u ∈ Ioo 0 r) :
          heatFlow (fun z => H (u,z)^2/2) (r-u) y ≤ (M*Real.exp (M*u))*(J/2) := by
        let e := M*(1/2:ℝ)^n
        let D := (M/2)*Real.exp (M*u)
        have he : 0 ≤ e := by dsimp [e]; positivity
        have hD : 0 ≤ D := by dsimp [D]; positivity
        have hm : Measurable (fun z => heatFlow f u z) :=
          (measurable_heatFlow_pair hf).comp ((measurable_const (a := u)).prodMk measurable_id)
        have hS : Measurable (fun z => H (u,z)^2/2) :=
          ((hH.measurable.comp ((measurable_const (a := u)).prodMk measurable_id)).pow_const 2).div_const 2
        have hLe (z : ℝ) : H (u,z)^2/2 ≤ D*(heatFlow f u z+e) := by
          have hh := hH.nonneg u z
          have hM' := (le_abs_self _).trans (hBound u hu.1.le z)
          have h := mul_le_mul hM' (ih u hu.1 z) hh hM
          calc
            _ ≤ (M*(Real.exp (M*u)*(heatFlow f u z+e)))/2 := by
              have hh' := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)
              simpa only [pow_two,e] using hh'
            _ = _ := by dsimp [D]; ring
        refine (heatFlow_mono_bounded hS ((hm.add_const e).const_mul D)
          (M := M^2/2) (N := D*(L+e)) (fun z => ?_) (fun z => ?_) hLe (r-u) y).trans_eq ?_
        · rw [abs_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (hH.nonneg _ _) ((le_abs_self _).trans (hBound u hu.1.le z)) 2)
            (by norm_num)
        · rw [abs_mul,abs_of_nonneg hD]
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
            (add_le_add (abs_heatFlow_le hf hfb u z) (abs_of_nonneg he).le)) hD
        · rw [heatFlow_const_mul,heatFlow_add_bounded hm measurable_const
            (fun z => abs_heatFlow_le hf hfb u z) (fun _ => le_rfl),
            heatFlow_const,heatFlow_semigroup hf hfb (sub_nonneg.mpr hu.2.le) hu.1.le,
            sub_add_cancel]
          dsimp [D,J,e]
          ring
      have hCont : Continuous (fun u => (M*Real.exp (M*u))*(J/2)) := by fun_prop
      have hMajor : IntegrableOn (fun u => (M*Real.exp (M*u))*(J/2)) (Ioo 0 r) :=
        (hCont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hI : (∫ u in Ioo 0 r, heatFlow (fun z => H (u,z)^2/2) (r-u) y) ≤
          (Real.exp (M*r)-1)*(J/2) := by
        refine (integral_mono_of_nonneg ?_ hMajor
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => hSource u hu)).trans_eq ?_
        · exact ae_of_all _ fun _ => heatFlow_nonneg_of_nonneg
            (fun _ => div_nonneg (sq_nonneg _) (by norm_num)) _ _
        · rw [integral_mul_const,integral_exp_rate hr.le]
      refine ((hFree r hr y).trans (add_le_add_left hI _)).trans ?_
      have hPG := heatFlow_nonneg_of_nonneg hf₀ r y
      have hExp : 1 ≤ Real.exp (M*r) := Real.one_le_exp (mul_nonneg hM hr.le)
      have hProd := mul_nonneg (sub_nonneg.mpr hExp) hPG
      have hErr : 0 ≤ M*(1/2:ℝ)^n := by positivity
      dsimp [J]
      rw [pow_succ]
      nlinarith only [hProd,hErr]
  have hLim : Tendsto (fun n : ℕ => Real.exp (M*s)*(heatFlow f s x+M*(1/2:ℝ)^n))
      atTop (𝓝 (Real.exp (M*s)*heatFlow f s x)) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num)).const_mul M
    simpa only [mul_zero,add_zero] using (h.const_add (heatFlow f s x)).const_mul (Real.exp (M*s))
  have h := le_of_tendsto_of_tendsto' tendsto_const_nhds hLim (fun n => hInd n s hs x)
  simpa only [M,f,heatFlow_const_mul] using h

end SBM.SelectionScreenGlobalGaussian
