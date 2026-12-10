import SBM.SelectionPhysicalScreenWeights
import SBM.SelectionScreenAbsorption

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SBM.SelectionPhysicalScreenPerturbation

open SBM SBM.SelectionScreenAbsorption SBM.SelectionScreenInitialEnvelope
open SBM.SelectionPacking SBM.SelectionPhysicalScreenWeights
open SBM.SelectionTerminalScreenPairing SBM.SelectionFiniteKernelComparison
open SBM.SelectionScreenedVariance

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

/-- The exact point-source envelope used to make the actual physical
bridge kernel jointly measurable near start time zero. -/
theorem point_source_invSqrt_envelope {q c : ℝ} (hq : 0 ≤ q)
    {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    |V (r,z)| ≤ (q*kernelConstant)*(Real.sqrt r)⁻¹ := by
  rw [abs_of_nonneg (hV.2.1 r hr z).1, mul_assoc]
  change V (r,z) ≤ q * ((Real.sqrt (2*Real.pi))⁻¹ * (Real.sqrt r)⁻¹)
  rw [← SelectionFinitePointMild.finiteHeat_kernel_zero_invSqrt hr]
  exact (hV.2.1 r hr z).2.trans (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr _) hq)

private theorem physical_kernelOn_nonneg {q c : ℝ} (hq : 0 ≤ q)
    {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V) (v s y x : ℝ) :
    0 ≤ kernelOn V v s y x := by
  by_cases h : 0 ≤ v ∧ v < s
  · rw [kernelOn_eq h.1 h.2]
    have hU : IsPointSourceLimit q 0 (heatCoordinateShift 0 c V) := by
      simpa only [sub_self] using hV.spatial_shift c
    have hh := (finitePointSourceKilledHeatKernel_mem_Icc_free hq h.1 h.2 hU (y-c) (x-c)).1
    simpa only [finitePointSourceKilledHeatKernel_coordinate_shift, add_zero, sub_add_cancel] using hh
  · rw [kernelOn, if_neg h]

/-- The measurable nonnegative perturbation with its actual initial
test, spatial envelope, and positive-time mild equation. -/
structure IsPhysicalScreenPerturbation (V H : ℝ × ℝ → ℝ) (G : ℝ → ℝ)
    (a ζ c tilt A : ℝ) : Prop where
  measurable : Measurable H
  nonneg : ∀ s x, 0 ≤ H (s,x)
  initial : ∀ x, H (0,x) = tilt*G x
  envelope : ∀ s ≥ 0, ∀ x, H (s,x) ≤ A*tilt*screenWeight a s ζ c x
  mild : ∀ s > 0, ∀ x, H (s,x) =
    tilt * (∫ y, finitePointSourceKilledHeatKernel V 0 s y x * G y) +
      (∫ r in Ioo 0 s, ∫ z, finitePointSourceKilledHeatKernel V r s z x * H (r,z)^2)/2

/-- Instantiate the causal iteration with the jointly measurable
physical propagator. The initial contribution is exactly the
propagation of the given screen test, including its prescribed
value at time zero. -/
theorem exists_physical_dominated_screen_perturbation (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ L₁ L₂ M tilt : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hM : 0 ≤ M) (htilt : 0 < tilt)
    (hsmall : L₂*(1+2*(M*max 1 L₁))*tilt ≤ 1)
    {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V) {G : ℝ → ℝ}
    (hG : Measurable G) (hG₀ : ∀ x, 0 ≤ G x)
    (hGbound : ∀ x, G x ≤ M*screenWeight a 0 ζ c x)
    (hweight : ∀ s > 0, ∀ x,
      (∫⁻ y, ENNReal.ofReal (finitePointSourceKilledHeatKernel V 0 s y x *
        screenWeight a 0 ζ c y)) ≤ ENNReal.ofReal (L₁*screenWeight a s ζ c x) ∧
      (∫⁻ v in Ioo 0 s, ∫⁻ y, ENNReal.ofReal (finitePointSourceKilledHeatKernel V v s y x *
        screenWeight a v ζ c y^2)) ≤ ENNReal.ofReal (L₂*screenWeight a s ζ c x)) :
    ∃ H, IsPhysicalScreenPerturbation V H G a ζ c tilt (1+2*(M*max 1 L₁)) := by
  let K (p z : ℝ × ℝ) := kernelOn V z.1 p.1 z.2 p.2
  have hVm := hV.1
  have hK : Measurable (Function.uncurry K) :=
    measurable_kernelOn W hVm (fun _ hr y => point_source_invSqrt_envelope hq.le hV hr y)
      measurable_snd.fst measurable_fst.fst measurable_snd.snd measurable_fst.snd
  have hK₀ (p z : ℝ × ℝ) : 0 ≤ K p z := physical_kernelOn_nonneg hq.le hV ..
  let g (p : ℝ × ℝ) := if 0 < p.1 then ∫ y, kernelOn V 0 p.1 y p.2 * G y
    else if p.1 = 0 then G p.2 else 0
  let w (p : ℝ × ℝ) := screenWeight a (max p.1 0) ζ c p.2
  have hiG : Measurable (fun p : (ℝ × ℝ) × ℝ => kernelOn V 0 p.1.1 p.2 p.1.2 * G p.2) :=
    (measurable_kernelOn W hVm (fun _ hr y => point_source_invSqrt_envelope hq.le hV hr y)
      measurable_const measurable_fst.fst measurable_snd measurable_fst.snd).mul
      (hG.comp measurable_snd)
  have hg : Measurable g := by
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      hiG.stronglyMeasurable.integral_prod_right'.measurable
      (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        (hG.comp measurable_snd) measurable_const)
  have hw : Measurable w := by unfold w screenWeight; fun_prop
  have hg₀ (p : ℝ × ℝ) : 0 ≤ g p := by
    unfold g
    split
    · exact integral_nonneg fun y => mul_nonneg (physical_kernelOn_nonneg hq.le hV ..) (hG₀ y)
    · split <;> simp [hG₀]
  have hw₀ (p : ℝ × ℝ) : 0 ≤ w p := by
    dsimp [w, screenWeight]
    have hm : 0 ≤ max p.1 0 := le_max_right _ _
    exact mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg (by positivity) _)
  have hc₁ : 0 ≤ M*max 1 L₁ := mul_nonneg hM (zero_le_one.trans (le_max_left _ _))
  have hl (p : ℝ × ℝ) : g p ≤ (M*max 1 L₁)*w p := by
    rcases p with ⟨s,x⟩
    by_cases hs : 0 < s
    · have hW₀ : 0 ≤ screenWeight a s ζ c x := by simpa [w, max_eq_left hs.le] using hw₀ (s,x)
      obtain ⟨hi, hb⟩ := physical_screen_linear_integrable W hq ha hs hV (hweight s hs x).1
      rw [max_eq_right (mul_nonneg hL₁ hW₀)] at hb
      simp only [g,w,hs,if_true,max_eq_left hs.le,kernelOn_eq le_rfl hs]
      calc
        _ ≤ ∫ y, M*(finitePointSourceKilledHeatKernel V 0 s y x * screenWeight a 0 ζ c y) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) (hi.const_mul M) (ae_of_all _ fun y => ?_)
          · change 0 ≤ finitePointSourceKilledHeatKernel V 0 s y x * G y
            rw [← kernelOn_eq le_rfl hs]
            exact mul_nonneg (physical_kernelOn_nonneg hq.le hV ..) (hG₀ y)
          · change finitePointSourceKilledHeatKernel V 0 s y x * G y ≤
              M * (finitePointSourceKilledHeatKernel V 0 s y x * screenWeight a 0 ζ c y)
            rw [← kernelOn_eq le_rfl hs, mul_left_comm]
            exact mul_le_mul_of_nonneg_left (hGbound y) (physical_kernelOn_nonneg hq.le hV ..)
        _ ≤ _ := by
          rw [integral_const_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hb.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hW₀)) hM
    · by_cases h0 : s = 0
      · subst s
        simp only [g,w,lt_irrefl,if_false,if_true,max_self]
        refine (hGbound x).trans (mul_le_mul_of_nonneg_right ?_ (by simpa [w] using hw₀ (0,x)))
        exact (mul_one M).symm.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hM)
      · simpa only [g,hs,h0,if_false] using mul_nonneg hc₁ (hw₀ (s,x))
  have hQ (s x : ℝ) : (∫⁻ r in Ioo 0 s, ∫⁻ y, ENNReal.ofReal
      (K (s,x) (r,y) * w (r,y)^2)) ≤ ENNReal.ofReal (L₂*w (s,x)) := by
    by_cases hs : 0 < s
    · rw [show w (s,x) = screenWeight a s ζ c x by simp [w,max_eq_left hs.le]]
      refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_))) (hweight s hs x).2
      exact lintegral_congr (fun y => by simp only [K,w,kernelOn_eq hr.1.le hr.2, max_eq_left hr.1.le])
    · simp [Ioo_eq_empty_of_le (le_of_not_gt hs)]
  obtain ⟨H,hH,hB,hMild⟩ := exists_causal_screen_perturbation hK hK₀ hg hw hg₀ hw₀
    hc₁ hL₂ htilt hsmall hl hQ
  refine ⟨H,hH,fun s x => (hB (s,x)).1,?_ ,?_,?_⟩
  · intro x
    simpa [g] using hMild 0 x
  · intro s hs x
    simpa only [w,max_eq_left hs] using (hB (s,x)).2
  · intro s hs x
    have ht : (∫ r in Ioo 0 s, ∫ z, K (s,x) (r,z) * H (r,z)^2) =
        ∫ r in Ioo 0 s, ∫ z, finitePointSourceKilledHeatKernel V r s z x * H (r,z)^2 :=
      setIntegral_congr_fun measurableSet_Ioo fun r hr => integral_congr_ae
        (ae_of_all _ fun z => congrArg (· * H (r,z)^2) (kernelOn_eq (V := V) hr.1.le hr.2 z x))
    simpa only [g,hs,if_true,kernelOn_eq le_rfl hs,ht] using hMild s x


private theorem measurable_gaussianTest (b a c : ℝ) : Measurable (gaussianTest b a c) := by
  unfold gaussianTest
  fun_prop

private theorem gaussianTest_nonneg (b : ℝ) {a : ℝ} (ha : 0 ≤ a) (c y : ℝ) :
    0 ≤ gaussianTest b a c y := mul_nonneg (inv_nonneg.mpr ha) (Real.exp_pos _).le

private theorem dyadic_pos (k : ℕ) : 0 < dyadicRadius k := by unfold dyadicRadius; positivity

/-- At the chosen spectral exponent the actual Gaussian screen and every
finite prefix have perturbations at one positive tilt. The constants
also work at every pole, dyadic depth and compatible point strength. -/
theorem exists_physical_gaussian_screen_perturbations (W : PhysicalBridgeDrivingLaw ν)
    {ell C ζ b : ℝ} (hell : ell < 1) (hC : 0 < C) (hζ : 0 ≤ ζ) (hgap : 1/2+ζ < ell)
    (hb : 0 < b)
    (hEarly : ∀ {q : ℝ} {V : ℝ × ℝ → ℝ}, 0 < q → IsPointSourceLimit q 0 V →
      ∀ {v s : ℝ}, 0 < s → 0 ≤ v → v ≤ s/2 → ∀ y x,
      finitePointSourceKilledHeatKernel V v s y x ≤ C * s^(-(1/2 : ℝ)) *
        min 1 (((v+(q⁻¹)^2+y^2)/s)^ell)) :
    ∃ tilt > (0 : ℝ), ∃ A > (0 : ℝ),
      ∀ (usePrefix : Bool) (k : ℕ) {q c : ℝ}, 0 < q → (q⁻¹)^2 ≤ dyadicRadius k →
        ∀ {V : ℝ × ℝ → ℝ}, IsPointSourceLimit q c V →
        ∃ H, IsPhysicalScreenPerturbation V H
          (if usePrefix then prefixTest b k c else gaussianTest b (dyadicRadius k) c)
          (dyadicRadius k) (if usePrefix then 0 else ζ) c tilt A := by
  obtain ⟨LinP,hLinP,QuadP,hQuadP,hWeightP⟩ :=
    physical_screen_weights hell hC (show 0 ≤ (0 : ℝ) from le_rfl)
      (by linarith : 1/2+(0 : ℝ) < ell) hEarly
  obtain ⟨LinS,hLinS,QuadS,hQuadS,hWeightS⟩ :=
    physical_screen_weights hell hC hζ hgap hEarly
  let M := 2+4/b^2
  let AP := 1+2*((2*M)*max 1 LinP)
  let AS := 1+2*(M*max 1 LinS)
  let A := max AP AS
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 < A := by
    have hAP : 0 < AP := by dsimp [AP]; positivity
    exact hAP.trans_le (le_max_left _ _)
  obtain ⟨tilt,htilt,hP,hS⟩ := exists_common_screen_tilt (QuadP*AP) (QuadS*AS)
  refine ⟨tilt,htilt,A,hA,?_⟩
  intro usePrefix k q c hq hqa V hV
  have weaken {H G z A' : _} (hp : IsPhysicalScreenPerturbation V H G (dyadicRadius k) z c tilt A')
      (hh : A' ≤ A) : IsPhysicalScreenPerturbation V H G (dyadicRadius k) z c tilt A := by
    refine ⟨hp.measurable,hp.nonneg,hp.initial,?_,hp.mild⟩
    intro s hs x
    have hw : 0 ≤ screenWeight (dyadicRadius k) s z c x := by
      have ha := dyadic_pos k
      unfold screenWeight
      positivity
    exact (hp.envelope s hs x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh htilt.le) hw)
  cases usePrefix
  · obtain ⟨H,hH⟩ := exists_physical_dominated_screen_perturbation W hq (dyadic_pos k)
        hLinS.le hQuadS.le hM htilt hS hV (measurable_gaussianTest b (dyadicRadius k) c)
        (gaussianTest_nonneg b (dyadic_pos k).le c)
        (gaussianTest_le_screenWeight hb (dyadic_pos k) (by linarith) c)
        (fun s hs x => hWeightS hq hV (dyadic_pos k) hqa hs x)
    exact ⟨H, weaken hH (le_max_right _ _)⟩
  · have hMeas : Measurable (prefixTest b k c) :=
      Finset.measurable_fun_sum _ (fun j _ => measurable_gaussianTest b (dyadicRadius j) c)
    have hNonneg (x : ℝ) : 0 ≤ prefixTest b k c x :=
      Finset.sum_nonneg (fun j _ => gaussianTest_nonneg b (dyadic_pos j).le c x)
    obtain ⟨H,hH⟩ := exists_physical_dominated_screen_perturbation W hq (dyadic_pos k)
        hLinP.le hQuadP.le (mul_nonneg (by norm_num) hM) htilt hP hV hMeas hNonneg
        (prefixTest_le_screenWeight hb k c)
        (fun s hs x => hWeightP hq hV (dyadic_pos k) hqa hs x)
    exact ⟨H, weaken hH (le_max_left _ _)⟩


/-- The physical global bounds supply an admissible exponent and
perturbations directly from the bridge driving law. -/
theorem exists_physical_gaussian_screen_perturbations_of_drivingLaw
    (W : PhysicalBridgeDrivingLaw ν) {d b : ℝ} (hd : 1/4 < d) (hd' : d < 1/2) (hb : 0 < b) :
    ∃ ell ∈ Ioo (1/2 : ℝ) 1, ∀ ζ ≥ 0, 1/2+ζ < ell →
      ∃ tilt > (0 : ℝ), ∃ A > (0 : ℝ),
        ∀ (usePrefix : Bool) (k : ℕ) {q c : ℝ}, 0 < q → (q⁻¹)^2 ≤ dyadicRadius k →
          ∀ {V : ℝ × ℝ → ℝ}, IsPointSourceLimit q c V →
          ∃ H, IsPhysicalScreenPerturbation V H
            (if usePrefix then prefixTest b k c else gaussianTest b (dyadicRadius k) c)
            (dyadicRadius k) (if usePrefix then 0 else ζ) c tilt A := by
  obtain ⟨B,hB,F,hF,hFB,ell,hell,hNorm,C,hC,hKernel⟩ :=
    exists_physicalProposalKernel_upper_of_drivingLaw W hd hd'
  refine ⟨ell,hell,fun ζ hζ hgap =>
    exists_physical_gaussian_screen_perturbations W hell.2 hC hζ hgap hb ?_⟩
  intro q V hq hV v s hs hv hvs y x
  have hdom (r : ℝ) (hr : 0 < r) (z : ℝ) :
      V (r,z) ≤ V (0+r,z) ∧ V (0+r,z) ≤ (q*kernelConstant)/Real.sqrt r := by
    simp only [zero_add, le_refl, true_and, div_eq_mul_inv]
    exact (le_abs_self _).trans (point_source_invSqrt_envelope hq.le hV hr z)
  simpa only [zero_add,sub_zero] using ((hKernel hq hV hV.1 hdom).1 hs hv hvs y x).2

end SBM.SelectionPhysicalScreenPerturbation
