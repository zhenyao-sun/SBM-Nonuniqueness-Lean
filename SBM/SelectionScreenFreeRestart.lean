import SBM.SelectionScreenFreeMild
import SBM.InfinitePointSourceRestart

open MeasureTheory Set

namespace SBM.SelectionScreenFreeRestart

open SBM SBM.SelectionSignedScreenKernelRestart SBM.SelectionPhysicalScreenPerturbation
open SBM.SelectionScreenFreeMild SBM.SelectionScreenedVariance

private theorem heatFlow_source_integrable_envelope {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) {a s : ℝ} {m : ℝ → ℝ}
    (hm : IntegrableOn m (Ioo a s)) (h : ∀ r ∈ Ioo a s, ∀ z, |g (r,z)| ≤ m r) (x : ℝ) :
    IntegrableOn (fun r => heatFlow (fun y => g (r,y)) (s-r) x) (Ioo a s) := by
  refine hm.mono' (((measurable_heatFlow_source_varying hg s).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
  exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
    (Real.norm_eq_abs _).trans_le (abs_heatFlow_le
      (hg.comp (measurable_const.prodMk measurable_id)) (h r hr) _ _)

private theorem heatFlow_sub_bounded_local {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {M N : ℝ}
    (hM : ∀ z, |f z| ≤ M) (hN : ∀ z, |g z| ≤ N) (s x : ℝ) :
    heatFlow (fun z => f z-g z) s x = heatFlow f s x-heatFlow g s x := by
  have h := heatFlow_add_bounded hf hg.neg hM (fun z => by simpa only [abs_neg] using hN z) s x
  rw [show (fun z => -g z) = (fun z => (-1:ℝ)*g z) by funext z; ring,
    heatFlow_const_mul, neg_one_mul] at h
  simpa only [sub_eq_add_neg] using h

private theorem heatDuhamel_sub_integrable_envelopes {g h : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hh : Measurable h) {a s : ℝ} {m n : ℝ → ℝ}
    (hm : IntegrableOn m (Ioo a s)) (hn : IntegrableOn n (Ioo a s))
    (hgm : ∀ r ∈ Ioo a s, ∀ z, |g (r,z)| ≤ m r)
    (hhn : ∀ r ∈ Ioo a s, ∀ z, |h (r,z)| ≤ n r) (x : ℝ) :
    heatDuhamel (g-h) a s x = heatDuhamel g a s x-heatDuhamel h a s x := by
  unfold heatDuhamel
  rw [← integral_sub (heatFlow_source_integrable_envelope hg hm hgm x)
    (heatFlow_source_integrable_envelope hh hn hhn x)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  exact heatFlow_sub_bounded_local (hg.comp (measurable_const.prodMk measurable_id))
    (hh.comp (measurable_const.prodMk measurable_id)) (hgm r hr) (hhn r hr) _ _

private theorem heatFlow_heatDuhamel_integrable_envelope
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) {a c s : ℝ} (hcs : c < s)
    {m : ℝ → ℝ} (hm : IntegrableOn m (Ioo a c))
    (hM : ∀ r ∈ Ioo a c, ∀ y, |g (r,y)| ≤ m r) (x : ℝ) :
    heatFlow (heatDuhamel g a c) (s-c) x =
      ∫ r in Ioo a c, heatFlow (fun y => g (r,y)) (s-r) x := by
  have hτ := sub_pos.mpr hcs
  let G (p : ℝ × ℝ) := heatFlow (fun y => g (p.2,y)) (c-p.2) p.1
  have hG : Measurable G := measurable_heatFlow_source_varying hg c
  let τ := (volume : Measure ℝ).prod (volume.restrict (Ioo a c))
  have hK : Measurable (fun y : ℝ => heatKernel (s-c) (x-y)) :=
    (continuous_heatKernel hτ).measurable.comp (measurable_const.sub measurable_id)
  have hdom : Integrable (fun p : ℝ × ℝ => heatKernel (s-c) (x-p.1)*m p.2) τ :=
    (integrable_heatKernel_sub hτ x).mul_prod hm
  have hInt : Integrable (fun p : ℝ × ℝ => heatKernel (s-c) (x-p.1)*G p) τ := by
    refine hdom.mono' ((hK.comp measurable_fst).mul hG).aestronglyMeasurable ?_
    have hpτ : ∀ᵐ p ∂τ, p.2 ∈ Ioo a c :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hpτ] with p hp
    have hb := abs_heatFlow_le (hg.comp (measurable_const.prodMk measurable_id)) (hM p.2 hp) (c-p.2) p.1
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left hb (heatKernel_nonneg _ _)
  rw [heatFlow,if_pos hτ]
  calc
    _ = ∫ y, ∫ r in Ioo a c, heatKernel (s-c) (x-y)*G (y,r) := by
      exact integral_congr_ae (ae_of_all _ fun y => (integral_const_mul _ _).symm)
    _ = ∫ r in Ioo a c, ∫ y, heatKernel (s-c) (x-y)*G (y,r) := integral_integral_swap hInt
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have h := heatFlow_semigroup (hg.comp (measurable_const.prodMk measurable_id))
        (hM r hr) hτ.le (sub_nonneg.mpr hr.2.le) x
      rw [heatFlow, if_pos hτ, show s-c+(c-r) = s-r by ring] at h
      exact h

set_option maxHeartbeats 500000 in
/-- Restart a free mild field after an integrable time singularity.
Only the spatial supremum of its source is used in the time bound. -/
theorem screen_free_mild_restart_envelope {f : ℝ → ℝ} {g w : ℝ × ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {a c s F : ℝ} (hac : a ≤ c) (hcs : c < s)
    (hF : ∀ x, |f x| ≤ F) {m : ℝ → ℝ} (hm : IntegrableOn m (Ioo a s))
    (hM : ∀ r ∈ Ioo a s, ∀ z, |g (r,z)| ≤ m r)
    (hLeft : ∀ x, w (c,x) = heatFlow f (c-a) x + heatDuhamel g a c x)
    (hRight : ∀ x, w (s,x) = heatFlow f (s-a) x + heatDuhamel g a s x) (x : ℝ) :
    w (s,x) = heatFlow (fun z => w (c,z)) (s-c) x + heatDuhamel g c s x := by
  have hmc := hm.mono_set (Ioo_subset_Ioo_right hcs.le)
  have hgc (r : ℝ) (hr : r ∈ Ioo a c) (z : ℝ) := hM r ⟨hr.1,hr.2.trans hcs⟩ z
  have hM' (z : ℝ) : |heatDuhamel g a c z| ≤ ∫ r in Ioo a c, m r := by
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      (heatFlow_source_integrable_envelope hg hmc hgc z).abs hmc measurableSet_Ioo fun r hr => ?_)
    exact abs_heatFlow_le (hg.comp (measurable_const.prodMk measurable_id)) (hgc r hr) _ _
  have hd : Measurable (heatDuhamel g a c) := by
    change Measurable ((fun p : ℝ × ℝ => heatDuhamel g a p.1 p.2) ∘ (fun z : ℝ => (c,z)))
    exact (measurable_heatDuhamel hg a).comp
      (show Measurable (fun z : ℝ => (c,z)) from measurable_const.prodMk measurable_id)
  have hf' : Measurable (fun y => heatFlow f (c-a) y) := by
    change Measurable ((fun p : ℝ × ℝ => heatFlow f p.1 p.2) ∘ (fun z : ℝ => (c-a,z)))
    exact (measurable_heatFlow_pair hf).comp
      (show Measurable (fun z : ℝ => (c-a,z)) from measurable_const.prodMk measurable_id)
  have hS := heatFlow_add_bounded hf' hd (abs_heatFlow_le hf hF (c-a)) hM' (s-c) x
  have hHeat := heatFlow_semigroup hf hF (sub_nonneg.mpr hcs.le) (sub_nonneg.mpr hac) x
  rw [show s-c+(c-a) = s-a by ring] at hHeat
  have hSource := heatFlow_heatDuhamel_integrable_envelope hg hcs hmc hgc x
  rw [hRight x,funext hLeft,hS,hHeat,hSource,add_assoc]
  congr 1
  let Q (r : ℝ) := heatFlow (fun z => g (r,z)) (s-r) x
  have hInt := heatFlow_source_integrable_envelope hg hm hM x
  have hL : IntervalIntegrable Q volume a c :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hac).mpr (hInt.mono_set (Ioo_subset_Ioo_right hcs.le))
  have hR : IntervalIntegrable Q volume c s :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hcs.le).mpr (hInt.mono_set (Ioo_subset_Ioo_left hac))
  simpa only [heatDuhamel,intervalIntegral.integral_of_le hac,intervalIntegral.integral_of_le hcs.le,
    intervalIntegral.integral_of_le (hac.trans hcs.le),integral_Ioc_eq_integral_Ioo] using
    (intervalIntegral.integral_add_adjacent_intervals hL hR).symm


variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

/-- The screen perturbation restarts on any positive slab with the
ordinary polynomial source of the signed-test argument. -/
theorem physical_screen_free_restart (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) {b s : ℝ} (hb : 0 < b) (hbs : b < s) (x : ℝ) :
    H (s,x) = heatFlow (fun y => H (b,y)) (s-b) x +
      heatDuhamel (fun p => H p^2/2 - V p*H p) b s x := by
  let M := A*tilt*a⁻¹
  let m (r : ℝ) := (q*kernelConstant*M)*(Real.sqrt r)⁻¹
  let g (p : ℝ × ℝ) := H p^2/2
  let k (p : ℝ × ℝ) := V p*H p
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hHb (r : ℝ) (hr : 0 ≤ r) (z : ℝ) : |H (r,z)| ≤ M :=
    (screen_perturbation_abs_le_shift ha hζ htilt.le hA hH hr z).trans
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (add_pos_of_pos_of_nonneg ha hr) ha).mpr
        (le_add_of_nonneg_right hr)) (mul_nonneg hA htilt.le))
  have hg : Measurable g := (hH.measurable.pow_const 2).div_const 2
  have hk : Measurable k := hV.1.mul hH.measurable
  have hgb (r : ℝ) (hr : 0 ≤ r) (z : ℝ) : |g (r,z)| ≤ M^2/2 := by
    change |H (r,z)^2/2| ≤ _
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
    exact div_le_div_of_nonneg_right (by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hHb r hr z) 2) (by norm_num)
  have hkb (r : ℝ) (hr : 0 < r) (z : ℝ) : |k (r,z)| ≤ m r := by
    change |V (r,z)*H (r,z)| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (point_source_invSqrt_envelope hq.le hV hr z) (hHb r hr.le z)
      (abs_nonneg _) (by unfold kernelConstant; positivity)).trans_eq (by dsimp [m]; ring)
  have hm (r : ℝ) (hr : 0 < r) : IntegrableOn m (Ioo 0 r) :=
    ((integrableOn_invSqrt_pos hr.le).mono_set (Ioo_subset_Ioo_left le_rfl)).const_mul _
  have hf (z : ℝ) : |tilt*G z| ≤ M := by rw [← hH.initial z]; exact hHb 0 le_rfl z
  have hEq (r : ℝ) (hr : 0 < r) (z : ℝ) :
      H (r,z) = heatFlow (fun y => tilt*G y) (r-0) z + heatDuhamel (g-k) 0 r z := by
    have hSubtract := heatDuhamel_sub_integrable_envelopes hg hk
      (a := 0) (s := r) (m := fun _ => M^2/2)
      (integrableOn_const (by simp [Real.volume_Ioo])) (hm r hr)
      (fun v hv => hgb v hv.1.le) (fun v hv => hkb v hv.1) z
    rw [sub_zero,hSubtract]
    have h := physical_screen_free_mild W hq ha hζ htilt hA hV hH hG hr z
    change H (r,z) = heatFlow (fun y => tilt*G y) r z +
      heatDuhamel g 0 r z - heatDuhamel k 0 r z at h
    linarith only [h]
  have hConst : IntegrableOn (fun _ : ℝ => M^2/2) (Ioo 0 s) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hDom : IntegrableOn (fun r : ℝ => M^2/2+m r) (Ioo 0 s) :=
    hConst.add (hm s (hb.trans hbs))
  have hBound (r : ℝ) (hr : r ∈ Ioo 0 s) (z : ℝ) : |(g-k) (r,z)| ≤ M^2/2+m r :=
    (abs_sub _ _).trans (add_le_add (hgb r hr.1.le z) (hkb r hr.1 z))
  have h := screen_free_mild_restart_envelope (w := H) (g := g-k) (f := fun y => tilt*G y)
    (a := 0) (c := b) (s := s) (m := fun r => M^2/2+m r)
    (hG.const_mul tilt) (hg.sub hk) hb.le hbs hf hDom hBound
    (hEq b hb) (hEq s (hb.trans hbs)) x
  exact h

/-- The actual signed log-Laplace profile has the quadratic-absorption
restart, with its own signed slice as initial data. Consequently the
existing absorption regularity lemmas can be applied on positive slabs. -/
theorem physical_signed_screen_absorption_restart (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) {b s : ℝ} (hb : 0 < b) (hbs : b < s) (x : ℝ) :
    let U := V-H
    U (s,x) = quadraticAbsorptionMap (fun y => U (b,y)) U b s x := by
  let M := A*tilt*a⁻¹
  let B := (q*kernelConstant)*(Real.sqrt b)⁻¹
  let g (p : ℝ × ℝ) := -(1/2:ℝ)*V p^2
  let k (p : ℝ × ℝ) := H p^2/2-V p*H p
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 ≤ B := by unfold B kernelConstant; positivity
  have hHb (r : ℝ) (hr : b ≤ r) (z : ℝ) : |H (r,z)| ≤ M :=
    (screen_perturbation_abs_le_shift ha hζ htilt.le hA hH (hb.le.trans hr) z).trans
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by linarith : 0 < a+r) ha).mpr
        (le_add_of_nonneg_right (hb.le.trans hr))) (mul_nonneg hA htilt.le))
  have hVb (r : ℝ) (hr : b ≤ r) (z : ℝ) : |V (r,z)| ≤ B :=
    (point_source_invSqrt_envelope hq.le hV (hb.trans_le hr) z).trans
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (Real.sqrt_pos.mpr (hb.trans_le hr))
        (Real.sqrt_pos.mpr hb)).mpr (Real.sqrt_le_sqrt hr)) (by unfold kernelConstant; positivity))
  have hg : Measurable g := (hV.1.pow_const 2).const_mul _
  have hk : Measurable k := ((hH.measurable.pow_const 2).div_const 2).sub (hV.1.mul hH.measurable)
  have hgb (r : ℝ) (hr : r ∈ Ioo b s) (z : ℝ) : |g (r,z)| ≤ B^2/2 := by
    simp only [g,abs_mul,abs_neg,abs_div,abs_one,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_pow]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hVb r hr.1.le z) 2
    linarith only [hh]
  have hkb (r : ℝ) (hr : r ∈ Ioo b s) (z : ℝ) : |k (r,z)| ≤ M^2/2+B*M := by
    apply (abs_sub _ _).trans
    simp only [abs_mul,abs_div,abs_pow,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact add_le_add (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hHb r hr.1.le z) 2) (by norm_num))
      (mul_le_mul (hVb r hr.1.le z) (hHb r hr.1.le z) (abs_nonneg _) hB)
  have hHeat := heatFlow_sub_bounded_local (hV.1.comp (measurable_const.prodMk measurable_id))
    (hH.measurable.comp (measurable_const.prodMk measurable_id)) (hVb b le_rfl)
    (hHb b le_rfl) (s-b) x
  have hD := heatDuhamel_sub_integrable_envelopes hg hk
    (integrableOn_const (by simp [Real.volume_Ioo])) (integrableOn_const (by simp [Real.volume_Ioo]))
    hgb hkb x
  have he : (g-k) = fun p => -(1/2:ℝ)*(V p-H p)^2 := by funext p; dsimp [g,k]; ring
  rw [he,heatDuhamel_const_mul] at hD
  have hVeq := hV.restart hq.le hb hbs x
  rw [quadraticAbsorptionMap] at hVeq
  have hHeq := physical_screen_free_restart W hq ha hζ htilt hA hV hH hG hb hbs x
  change heatFlow (fun z => V (b,z)-H (b,z)) (s-b) x =
    heatFlow (fun z => V (b,z)) (s-b) x - heatFlow (fun z => H (b,z)) (s-b) x at hHeat
  have hLin := heatDuhamel_const_mul (fun p => V p^2) (-(1/2:ℝ)) b s x
  change heatDuhamel g b s x = _ at hLin
  rw [hLin] at hD
  dsimp only [k] at hD
  change V (s,x)-H (s,x) = _
  rw [quadraticAbsorptionMap]
  change _ = heatFlow (fun y => V (b,y)-H (b,y)) (s-b) x -
    1/2*heatDuhamel (fun p => (V p-H p)^2) b s x
  rw [hHeat,hVeq,hHeq]
  linarith only [hD]


/-- The initial screen differs from its free heat evolution by a
uniform sum of an order-`s` term and an order-`sqrt s` term. -/
theorem physical_screen_initial_heat_error (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    let M := A*tilt*a⁻¹
    |H (s,x)-heatFlow (fun y => tilt*G y) s x| ≤
      (M^2/2)*s + 2*(q*kernelConstant*M)*Real.sqrt s := by
  let M := A*tilt*a⁻¹
  let m (r : ℝ) := (q*kernelConstant*M)*(Real.sqrt r)⁻¹
  let g (p : ℝ × ℝ) := H p^2/2
  let k (p : ℝ × ℝ) := V p*H p
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hHb (r : ℝ) (hr : 0 ≤ r) (y : ℝ) : |H (r,y)| ≤ M :=
    (screen_perturbation_abs_le_shift ha hζ htilt.le hA hH hr y).trans
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (add_pos_of_pos_of_nonneg ha hr) ha).mpr
        (le_add_of_nonneg_right hr)) (mul_nonneg hA htilt.le))
  have hg : Measurable g := (hH.measurable.pow_const 2).div_const 2
  have hk : Measurable k := hV.1.mul hH.measurable
  have hgb (r : ℝ) (hr : r ∈ Ioo 0 s) (y : ℝ) : |g (r,y)| ≤ M^2/2 := by
    change |H (r,y)^2/2| ≤ _
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
    exact div_le_div_of_nonneg_right (by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hHb r hr.1.le y) 2) (by norm_num)
  have hkb (r : ℝ) (hr : r ∈ Ioo 0 s) (y : ℝ) : |k (r,y)| ≤ m r := by
    change |V (r,y)*H (r,y)| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (point_source_invSqrt_envelope hq.le hV hr.1 y) (hHb r hr.1.le y)
      (abs_nonneg _) (by unfold kernelConstant; positivity)).trans_eq (by dsimp [m]; ring)
  have hm : IntegrableOn m (Ioo 0 s) :=
    ((integrableOn_invSqrt_pos hs.le).mono_set (Ioo_subset_Ioo_left le_rfl)).const_mul _
  have hi := heatFlow_source_integrable_envelope hk hm hkb x
  have hInt : (∫ r in Ioo 0 s, m r) = 2*(q*kernelConstant*M)*Real.sqrt s := by
    rw [show m = (fun r => (q*kernelConstant*M)*(Real.sqrt r)⁻¹) from rfl,
      integral_const_mul,integral_invSqrt_pos hs.le]
    ring
  have hD : |heatDuhamel k 0 s x| ≤ 2*(q*kernelConstant*M)*Real.sqrt s := by
    rw [← hInt]
    refine abs_integral_le_integral_abs.trans
      (setIntegral_mono_on hi.abs hm measurableSet_Ioo fun r hr => ?_)
    exact abs_heatFlow_le (hk.comp (measurable_const.prodMk measurable_id)) (hkb r hr) _ _
  rw [physical_screen_free_mild W hq ha hζ htilt hA hV hH hG hs x]
  change |heatFlow (fun y => tilt*G y) s x + heatDuhamel g 0 s x -
    heatDuhamel k 0 s x - heatFlow (fun y => tilt*G y) s x| ≤ _
  rw [show heatFlow (fun y => tilt*G y) s x + heatDuhamel g 0 s x -
    heatDuhamel k 0 s x - heatFlow (fun y => tilt*G y) s x =
    heatDuhamel g 0 s x-heatDuhamel k 0 s x by ring]
  exact (abs_sub _ _).trans (add_le_add
    (by simpa only [sub_zero] using abs_heatDuhamel_le hg hs.le hgb x) hD)

end SBM.SelectionScreenFreeRestart
