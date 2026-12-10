import SBM.SelectionScreenPositiveResolvent

open MeasureTheory Set
open scoped ENNReal

namespace SBM.SelectionScreenFreeMild

open SBM SBM.SelectionFiniteKernelComparison SBM.SelectionSignedScreenKernelRestart
open SBM.SelectionPhysicalScreenPerturbation SBM.SelectionScreenPositiveResolvent

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

private noncomputable def screenStart (t : ℝ) : Measure ℝ :=
  Measure.dirac 0 + (volume : Measure ℝ).restrict (Ioo 0 t)

/-- A time atom gives the original test and the continuous part gives
the quadratic source. Causality restricts the latter to the current
observation time, even when the start measure was fixed later. -/
private theorem integrate_screen_start {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    {G : ℝ → ℝ} (hG : Measurable G)
    {H : ℝ × ℝ → ℝ} (hH : Measurable H) {r t tilt M : ℝ}
    (hr : 0 < r) (hrt : r ≤ t)
    (hG₀ : ∀ y, 0 ≤ tilt*G y) (hGb : ∀ y, tilt*G y ≤ M)
    (hHb : ∀ v ∈ Ioo 0 t, ∀ y, H (v,y)^2/2 ≤ M)
    {x : ℝ} (hF₀ : ∀ v ≥ 0, ∀ y, 0 ≤ F (v,y))
    (hFle : ∀ v ≥ 0, ∀ y, F (v,y) ≤ heatKernel (r-v) (x-y)) :
    let d (p : ℝ × ℝ) := if p.1 = 0 then tilt*G p.2 else H p^2/2
    (∫⁻ p, ENNReal.ofReal (F p * d p) ∂((screenStart t).prod volume)) =
      ENNReal.ofReal
        ((∫ y, F (0,y)*(tilt*G y)) + ∫ v in Ioo 0 r, ∫ y, F (v,y)*(H (v,y)^2/2)) := by
  let d (p : ℝ × ℝ) := if p.1 = 0 then tilt*G p.2 else H p^2/2
  have hd : Measurable d := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((hG.comp measurable_snd).const_mul tilt) ((hH.pow_const 2).div_const 2)
  let L (v y : ℝ) := F (v,y)*d (v,y)
  have hL : Measurable (Function.uncurry L) := hF.mul hd
  have hd0 (v y : ℝ) : 0 ≤ d (v,y) := by
    by_cases h : v = 0
    · simpa [d,h] using hG₀ y
    · simpa [d,h] using (div_nonneg (sq_nonneg (H (v,y))) (by norm_num : (0:ℝ) ≤ 2))
  have hdc (v : ℝ) (hv : v = 0 ∨ v ∈ Ioo 0 t) (y : ℝ) : d (v,y) ≤ M := by
    rcases hv with rfl | hv
    · simpa [d] using hGb y
    · simpa [d,hv.1.ne'] using hHb v hv y
  have hL0 (v : ℝ) (hv : 0 ≤ v) (y : ℝ) : 0 ≤ L v y := mul_nonneg (hF₀ v hv y) (hd0 v y)
  have hLate (v : ℝ) (hv : r ≤ v) (y : ℝ) : F (v,y) = 0 := by
    have hh := hFle v (hr.le.trans hv) y
    rw [heatKernel, if_neg (by linarith)] at hh
    exact le_antisymm hh (hF₀ v (hr.le.trans hv) y)
  have hSlice (v : ℝ) (hv : v = 0 ∨ v ∈ Ioo 0 t) (hvr : v < r) :
      Integrable (L v) ∧ (∫ y, L v y) ≤ M := by
    have hv' : 0 ≤ v := hv.elim (fun h => h.symm.le) (fun h => h.1.le)
    have hm : Measurable (L v) := hL.comp (measurable_const.prodMk measurable_id)
    have hInt := (integrable_heatKernel_sub (sub_pos.mpr hvr) x).mul_const M
    have hb (y : ℝ) : L v y ≤ heatKernel (r-v) (x-y)*M :=
      mul_le_mul (hFle v hv' y) (hdc v hv y) (hd0 v y) (heatKernel_nonneg _ _)
    have hb' : Integrable (L v) :=
      hInt.mono' hm.aestronglyMeasurable (ae_of_all _ fun y =>
        (Real.norm_of_nonneg (hL0 v hv' y)).trans_le (hb y))
    refine ⟨hb', (integral_mono hb' hInt hb).trans_eq ?_⟩
    rw [integral_mul_const,integral_heatKernel_sub (sub_pos.mpr hvr) x,one_mul]
  have hLm : Measurable (fun v => ∫ y, L v y) := hL.stronglyMeasurable.integral_prod_right'.measurable
  have hOuter : IntegrableOn (fun v => ∫ y, L v y) (Ioo 0 r) := by
    refine (integrable_const M).mono' hLm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [Real.norm_of_nonneg (integral_nonneg fun y => hL0 v hv.1.le y)]
    exact (hSlice v (Or.inr ⟨hv.1,hv.2.trans_le hrt⟩) hv.2).2
  have hof (v : ℝ) (hv : v = 0 ∨ v ∈ Ioo 0 r) :
      (∫⁻ y, ENNReal.ofReal (L v y)) = ENNReal.ofReal (∫ y, L v y) := by
    have hv₀ : 0 ≤ v := hv.elim (fun h => h.symm.le) (fun h => h.1.le)
    have hv' : v = 0 ∨ v ∈ Ioo 0 t := hv.imp id (fun h => ⟨h.1,h.2.trans_le hrt⟩)
    have hvlt : v < r := hv.elim (fun h => h.symm ▸ hr) (fun h => h.2)
    exact (ofReal_integral_eq_lintegral_ofReal (hSlice v hv' hvlt).1 (ae_of_all _ (hL0 v hv₀))).symm
  have hsCut : (∫⁻ v in Ioo 0 t, ∫⁻ y, ENNReal.ofReal (L v y)) =
      ∫⁻ v in Ioo 0 r, ∫⁻ y, ENNReal.ofReal (L v y) := by
    have he : (volume.restrict (Ioo 0 t)).restrict (Ioo 0 r) = (volume : Measure ℝ).restrict (Ioo 0 r) := by
      rw [Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr (Ioo_subset_Ioo_right hrt)]
    rw [← he, ← lintegral_indicator (μ := volume.restrict (Ioo 0 t)) (s := Ioo 0 r) measurableSet_Ioo]
    · apply setLIntegral_congr_fun measurableSet_Ioo
      intro v hv
      by_cases hs : v ∈ Ioo 0 r
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs]
        have hv' : r ≤ v := le_of_not_gt (fun hh => hs ⟨hv.1,hh⟩)
        simp [L,hLate v hv']
  change (∫⁻ p, ENNReal.ofReal ((Function.uncurry L) p) ∂((screenStart t).prod volume)) = _
  rw [lintegral_prod _ hL.ennreal_ofReal.aemeasurable, screenStart,lintegral_add_measure,
    lintegral_dirac' _ hL.ennreal_ofReal.lintegral_prod_right]
  simp only [Function.uncurry_apply_pair]
  rw [hsCut,hof 0 (Or.inl rfl)]
  have hLast :
      (∫⁻ v in Ioo 0 r, ∫⁻ y, ENNReal.ofReal (L v y)) =
        ENNReal.ofReal (∫ v in Ioo 0 r, ∫ y, L v y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hOuter
      ((ae_restrict_mem measurableSet_Ioo).mono fun v hv => integral_nonneg (hL0 v hv.1.le))]
    exact setLIntegral_congr_fun measurableSet_Ioo fun v hv => hof v (Or.inr hv)
  rw [hLast,← ENNReal.ofReal_add (integral_nonneg (hL0 0 le_rfl))
    (integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono
      fun v hv => integral_nonneg (hL0 v hv.1.le)))]
  congr 1
  congr 1
  · simp [L,d]
  · exact setIntegral_congr_fun measurableSet_Ioo fun v hv => by simp [L,d,hv.1.ne']


/-- The constructed physical perturbation satisfies the free heat
equation with the actual polynomial source. The signed killing term
is integrable down to the initial endpoint. -/
theorem physical_screen_free_mild (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    H (t,x) = heatFlow (fun y => tilt*G y) t x +
      heatDuhamel (fun p => H p^2/2) 0 t x -
      heatDuhamel (fun p => V p*H p) 0 t x := by
  let M := A*tilt*a⁻¹
  let N := max M (M^2/2)
  let D (p : ℝ × ℝ) := if p.1 = 0 then tilt*G p.2 else H p^2/2
  let μ := (screenStart t).prod (volume : Measure ℝ)
  let ω := (volume.restrict (Ioo 0 t)).prod (volume : Measure ℝ)
  letI : IsFiniteMeasure (screenStart t) := by dsimp [screenStart]; infer_instance
  letI : SFinite μ := by dsimp [μ]; infer_instance
  let K (p z : ℝ × ℝ) := kernelOn V p.1 z.1 p.2 z.2
  let P (p z : ℝ × ℝ) := heatKernel (z.1-p.1) (z.2-p.2)
  have hK : Measurable (Function.uncurry K) := measurable_kernelOn W hV.1
    (fun _ hr z => point_source_invSqrt_envelope hq.le hV hr z)
    measurable_fst.fst measurable_snd.fst measurable_fst.snd measurable_snd.snd
  have hP : Measurable (Function.uncurry P) :=
    measurable_heatKernel_parameters.comp ((measurable_snd.fst.sub measurable_fst.fst).prodMk
      (measurable_snd.snd.sub measurable_fst.snd))
  have hD : Measurable D := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((hG.comp measurable_snd).const_mul tilt) ((hH.measurable.pow_const 2).div_const 2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hHcap (r : ℝ) (hr : 0 ≤ r) (z : ℝ) : |H (r,z)| ≤ M :=
    (screen_perturbation_abs_le_shift ha hζ htilt.le hA hH hr z).trans
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (add_pos_of_pos_of_nonneg ha hr) ha).mpr
         (le_add_of_nonneg_right hr)) (mul_nonneg hA htilt.le))
  have hG₀ (y : ℝ) : 0 ≤ tilt*G y := hH.initial y ▸ hH.nonneg 0 y
  have hGb (y : ℝ) : tilt*G y ≤ N := by
    rw [← hH.initial y]
    exact (le_abs_self _).trans ((hHcap 0 le_rfl y).trans (le_max_left _ _))
  have hHb (r : ℝ) (hr : r ∈ Ioo 0 t) (y : ℝ) : H (r,y)^2/2 ≤ N := by
    refine (div_le_div_of_nonneg_right ?_ (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_right _ _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hHcap r hr.1.le y) 2
  have hD₀ (p : ℝ × ℝ) : 0 ≤ D p := by
    unfold D
    split
    · exact hG₀ _
    · positivity
  have hAct (r : ℝ) (hr : 0 < r) (hrt : r ≤ t) (z : ℝ) :
      (∫⁻ p, ENNReal.ofReal (K p (r,z)*D p) ∂μ) = ENNReal.ofReal (H (r,z)) := by
    have h := integrate_screen_start (F := fun p => K p (r,z)) (x := z)
      (hK.comp (measurable_id.prodMk measurable_const))
      hG hH.measurable hr hrt hG₀ hGb hHb
      (fun v hv y => (physical_kernelOn_domination hq.le hV hv r y z).1)
      (fun v hv y => (physical_kernelOn_domination hq.le hV hv r y z).2)
    dsimp only at h
    change (∫⁻ p, ENNReal.ofReal (K p (r,z)*D p) ∂μ) = _ at h
    rw [h]
    congr 1
    rw [hH.mild r hr z]
    congr 1
    · rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y => by
        change kernelOn V 0 r y z*(tilt*G y) =
          tilt*(finitePointSourceKilledHeatKernel V 0 r y z*G y)
        rw [kernelOn_eq le_rfl hr]
        ring)
    · rw [← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioo fun v hv => by
        rw [← integral_div]
        exact integral_congr_ae (ae_of_all _ fun y => by
          simp only [K,kernelOn_eq hv.1.le hv.2,mul_div_assoc])
  have hFree (r : ℝ) (hr : 0 < r) (hrt : r ≤ t) (z : ℝ) :
      (∫⁻ p, ENNReal.ofReal (P p (r,z)*D p) ∂μ) =
        ENNReal.ofReal (heatFlow (fun y => tilt*G y) r z +
          heatDuhamel (fun p => H p^2/2) 0 r z) := by
    have h := integrate_screen_start (F := fun p => P p (r,z)) (x := z)
      (hP.comp (measurable_id.prodMk measurable_const))
      hG hH.measurable hr hrt hG₀ hGb hHb
      (fun v _ y => heatKernel_nonneg (r-v) (z-y)) (fun v _ y => le_rfl)
    dsimp only at h
    change (∫⁻ p, ENNReal.ofReal (P p (r,z)*D p) ∂μ) = _ at h
    rw [h]
    congr 1
    simp only [P,heatDuhamel,heatFlow, if_pos hr,sub_zero]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv => by simp [sub_pos.mpr hv.2]
  have hμ : ∀ᵐ p ∂μ, 0 ≤ p.1 := by
    refine Measure.quasiMeasurePreserving_fst.ae (ae_add_measure_iff.mpr ⟨by simp,?_⟩)
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hv => hv.1.le
  let F (z : ℝ × ℝ) := ENNReal.ofReal (P z (t,x)*V z)
  let L (p z : ℝ × ℝ) := F z * ENNReal.ofReal (K p z*D p)
  have htω : ∀ᵐ z ∂ω, z.1 ∈ Ioo 0 t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hF : Measurable F :=
    ((hP.comp (measurable_id.prodMk measurable_const)).mul hV.1).ennreal_ofReal
  have hL : Measurable (Function.uncurry L) :=
    (hF.comp measurable_snd).mul ((hK.mul (hD.comp measurable_fst)).ennreal_ofReal)
  have hTonelli (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
      ENNReal.ofReal (P p (t,x)*D p) = ENNReal.ofReal (K p (t,x)*D p) + ∫⁻ z, L p z ∂ω := by
    have hh := physical_kernel_positive_resolvent W hq.le hV hp p.2 x (s := t)
    let J (z : ℝ × ℝ) := ENNReal.ofReal (P z (t,x)*(V z*K p z))
    have hJ : Measurable J := ((hP.comp (measurable_id.prodMk measurable_const)).mul
      (hV.1.mul (hK.comp (measurable_const.prodMk measurable_id)))).ennreal_ofReal
    have hInt : (∫⁻ r in Ioo 0 t, ∫⁻ y, J (r,y)) * ENNReal.ofReal (D p) =
        ∫⁻ z, L p z ∂ω := by
      rw [← lintegral_prod _ hJ.aemeasurable, ← lintegral_mul_const _ hJ]
      refine lintegral_congr_ae ?_
      filter_upwards [htω] with z hz
      have hk : 0 ≤ K p z := (physical_kernelOn_domination hq.le hV hp z.1 p.2 z.2).1
      have hU : 0 ≤ V z := (hV.2.1 z.1 hz.1 z.2).1
      have hUk : 0 ≤ V z*K p z := mul_nonneg hU hk
      simp only [J,L,F,ENNReal.ofReal_mul' (hD₀ p), ENNReal.ofReal_mul' hk,
        ENNReal.ofReal_mul' hU, ENNReal.ofReal_mul' hUk, mul_assoc]
    rw [ENNReal.ofReal_mul' (hD₀ p),show P p (t,x) = _ from rfl,hh,add_mul,
      ← ENNReal.ofReal_mul' (hD₀ p)]
    exact congrArg (ENNReal.ofReal (K p (t,x)*D p) + ·) hInt
  have hFinal :
      ENNReal.ofReal (heatFlow (fun y => tilt*G y) t x + heatDuhamel (fun p => H p^2/2) 0 t x) =
        ENNReal.ofReal (H (t,x)) + ∫⁻ z, ENNReal.ofReal (P z (t,x)*(V z*H z)) ∂ω := by
    rw [← hFree t ht le_rfl x,← hAct t ht le_rfl x]
    calc
      _ = ∫⁻ p, ENNReal.ofReal (K p (t,x)*D p) + ∫⁻ z, L p z ∂ω ∂μ :=
        lintegral_congr_ae (hμ.mono hTonelli)
      _ = (∫⁻ p, ENNReal.ofReal (K p (t,x)*D p) ∂μ) + ∫⁻ z, ∫⁻ p, L p z ∂μ ∂ω := by
        rw [lintegral_add_left (by exact ((hK.comp (measurable_id.prodMk measurable_const)).mul
          hD).ennreal_ofReal), lintegral_lintegral_swap hL.aemeasurable]
      _ = _ := by
        congr 1
        apply lintegral_congr_ae
        filter_upwards [htω] with z hz
        simp only [L]
        have hm : Measurable (fun p => ENNReal.ofReal (K p z*D p)) :=
          ((hK.comp (measurable_id.prodMk measurable_const)).mul hD).ennreal_ofReal
        rw [lintegral_const_mul _ hm,hAct z.1 hz.1 hz.2.le z.2, ← ENNReal.ofReal_mul'
          (hH.nonneg z.1 z.2)]
        congr 1
        ring
  have hg : Measurable (fun p => V p*H p) := hV.1.mul hH.measurable
  have hgh (r : ℝ) (hr : r ∈ Ioo 0 t) (y : ℝ) : 0 ≤ V (r,y)*H (r,y) :=
    mul_nonneg (hV.2.1 r hr.1 y).1 (hH.nonneg r y)
  let B (r : ℝ) := ((q*SelectionScreenedVariance.kernelConstant)*M)*(Real.sqrt r)⁻¹
  have hB (r : ℝ) (hr : r ∈ Ioo 0 t) (y : ℝ) : |V (r,y)*H (r,y)| ≤ B r := by
    rw [abs_mul]
    exact (mul_le_mul (point_source_invSqrt_envelope hq.le hV hr.1 y)
      (hHcap r hr.1.le y) (abs_nonneg _) (by unfold SelectionScreenedVariance.kernelConstant; positivity)).trans_eq (by
      dsimp [B]; ring)
  have hI (r : ℝ) (hr : r ∈ Ioo 0 t) :
      Integrable (fun y => P (r,y) (t,x)*(V (r,y)*H (r,y))) := by
    have hm : Measurable (fun y => P (r,y) (t,x)*(V (r,y)*H (r,y))) :=
      (hP.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).mul
        (hg.comp (measurable_const.prodMk measurable_id))
    refine ((integrable_heatKernel_sub (sub_pos.mpr hr.2) x).mul_const (B r)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (hB r hr y) (heatKernel_nonneg _ _)
  have hFlow (r : ℝ) (hr : r ∈ Ioo 0 t) :
      |heatFlow (fun y => V (r,y)*H (r,y)) (t-r) x| ≤ B r :=
    abs_heatFlow_le (hg.comp (measurable_const.prodMk measurable_id)) (hB r hr) _ _
  have hTime : IntegrableOn (fun r => heatFlow (fun y => V (r,y)*H (r,y)) (t-r) x) (Ioo 0 t) := by
    refine (((integrableOn_invSqrt_pos ht.le).mono_set (Ioo_subset_Ioo_left le_rfl)).const_mul
      ((q*SelectionScreenedVariance.kernelConstant)*M)).mono'
      (((measurable_heatFlow_source_varying hg t).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr => (Real.norm_eq_abs _).trans_le (hFlow r hr)
  have hTimePos : 0 ≤ᵐ[volume.restrict (Ioo 0 t)]
      (fun r => heatFlow (fun y => V (r,y)*H (r,y)) (t-r) x) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
      change 0 ≤ heatFlow (fun y => V (r,y)*H (r,y)) (t-r) x
      rw [heatFlow, if_pos (sub_pos.mpr hr.2)]
      exact integral_nonneg fun y => mul_nonneg (heatKernel_nonneg _ _) (hgh r hr y)
  have hOf : (∫⁻ z, ENNReal.ofReal (P z (t,x)*(V z*H z)) ∂ω) =
      ENNReal.ofReal (heatDuhamel (fun p => V p*H p) 0 t x) := by
    have hm : Measurable (fun z => ENNReal.ofReal (P z (t,x)*(V z*H z))) :=
      ((hP.comp (measurable_id.prodMk measurable_const)).mul hg).ennreal_ofReal
    rw [lintegral_prod _ hm.aemeasurable,
      heatDuhamel, ofReal_integral_eq_lintegral_ofReal hTime hTimePos]
    exact setLIntegral_congr_fun measurableSet_Ioo fun r hr => by
      rw [heatFlow,if_pos (sub_pos.mpr hr.2)]
      exact (ofReal_integral_eq_lintegral_ofReal (hI r hr)
        (ae_of_all _ fun y => mul_nonneg (heatKernel_nonneg _ _) (hgh r hr y))).symm
  have hNonneg : 0 ≤ heatFlow (fun y => tilt*G y) t x + heatDuhamel (fun p => H p^2/2) 0 t x := by
    apply add_nonneg
    · rw [heatFlow,if_pos ht]
      exact integral_nonneg fun y => mul_nonneg (heatKernel_nonneg _ _) (hG₀ y)
    · exact setIntegral_nonneg measurableSet_Ioo fun r hr => by
        rw [heatFlow,if_pos (sub_pos.mpr hr.2)]
        exact integral_nonneg fun y => mul_nonneg (heatKernel_nonneg _ _) (by positivity)
  have hLoss : 0 ≤ heatDuhamel (fun p => V p*H p) 0 t x := integral_nonneg_of_ae hTimePos
  rw [hOf,← ENNReal.ofReal_add (hH.nonneg t x) hLoss] at hFinal
  have hEq := congrArg ENNReal.toReal hFinal
  rw [ENNReal.toReal_ofReal hNonneg,
    ENNReal.toReal_ofReal (add_nonneg (hH.nonneg t x) hLoss)] at hEq
  linarith

end SBM.SelectionScreenFreeMild
