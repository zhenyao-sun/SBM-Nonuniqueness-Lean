import SBM.SelectionProposalMacroboxLower
import SBM.PointSourceBarrierMild

open MeasureTheory Set

namespace SBM.SelectionProposalPhysicalMoments

open scoped ENNReal

open SBM SBM.SelectionFiniteKernelComparison SBM.SelectionFinitePointMild
open SBM.SelectionLaplaceMoments SBM.SelectionSemigroupPairing SBM.SelectionStrengthDerivative

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]


private theorem tent_integrable : Integrable tent :=
  continuous_tent.integrable_of_hasCompactSupport tent_hasCompactSupport

private theorem tent_inner_mass : (1/2 : ℝ) ≤ ∫ x in Icc (-(1/2 : ℝ)) (1/2), tent x := by
  have h := setIntegral_mono_on
    ((integrable_const (μ := volume.restrict (Icc (-(1/2 : ℝ)) (1/2))) (1/2 : ℝ)))
    tent_integrable.integrableOn measurableSet_Icc
    (fun x hx => by
      have hx' := abs_le.mpr hx
      unfold tent
      exact (show (1/2 : ℝ) ≤ 1 - |x| by linarith).trans (le_max_left _ _))
  norm_num [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc] at h ⊢
  exact h

private theorem kernel_spatial_eq (V : ℝ × ℝ → ℝ) (c r t y x : ℝ) :
    finitePointSourceKilledHeatKernel (heatCoordinateShift 0 c V) r t (y-c) (x-c) =
      finitePointSourceKilledHeatKernel V r t y x := by
  simpa only [add_zero, sub_add_cancel] using
    finitePointSourceKilledHeatKernel_coordinate_shift V 0 c r t (y-c) (x-c)

private theorem kernel_two_sided {q c : ℝ} (hq : 0 ≤ q)
    {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V) {r t : ℝ} (hr : 0 ≤ r) (ht : r < t)
    (y x : ℝ) :
    0 ≤ kernelOn V r t y x ∧ kernelOn V r t y x ≤ heatKernel (t-r) (x-y) := by
  have hv : IsPointSourceLimit q 0 (heatCoordinateShift 0 c V) := by
    simpa only [sub_self] using hV.spatial_shift c
  have h := finitePointSourceKilledHeatKernel_mem_Icc_free hq hr ht hv (y-c) (x-c)
  rw [kernel_spatial_eq, sub_sub_sub_cancel_right] at h
  simpa only [kernelOn_eq hr ht] using h

private theorem tested_tent_compact_lower {ell : ℝ} (hell : 0 ≤ ell)
    (hLow : PhysicalProposalCompactLower ell) :
    ∃ cK > (0 : ℝ), ∀ {m t c : ℝ}, 0 < m → 8*m ≤ t → 1 ≤ t → t ≤ 2 → |c| ≤ 1 →
      ∀ {V : ℝ × ℝ → ℝ}, IsPointSourceLimit (Real.sqrt m)⁻¹ c V →
      ∀ {r y : ℝ}, r ∈ Icc m (2*m) → |y-c| ≤ Real.sqrt m →
        cK*m^ell ≤ adjointPair tent (fun x y => kernelOn V r t y x) y := by
  obtain ⟨k, hk, hcomp⟩ := hLow (3/2 : ℝ)
  let A := k / Real.sqrt 2 * (1/2 : ℝ)^ell
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A/2, by positivity, ?_⟩
  intro m t c hm hmt ht₁ ht₂ hc V hV r y hr hy
  let q := (Real.sqrt m)⁻¹
  have hq : 0 < q := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  have hv : IsPointSourceLimit q 0 (heatCoordinateShift 0 c V) := by
    simpa only [sub_self] using hV.spatial_shift c
  have htime : (q^2)⁻¹ = m := by simp [q, inv_pow, Real.sq_sqrt hm.le]
  have hr₀ : 0 < r := hm.trans_le hr.1
  have hrt : 4*r ≤ t := by linarith only [hr.2, hmt]
  have hrt' : r < t := by linarith only [hrt, hr₀]
  have ht₀ := zero_lt_one.trans_le ht₁
  have hpow : m^ell * (1/2 : ℝ)^ell ≤ (r/t)^ell := by
    rw [← Real.mul_rpow hm.le (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact Real.rpow_le_rpow (by positivity) ((le_div_iff₀ ht₀).mpr (by nlinarith [hr.1])) hell
  have hnorm : k / Real.sqrt 2 ≤ k / Real.sqrt t :=
    div_le_div_of_nonneg_left hk.le (Real.sqrt_pos.mpr ht₀) (Real.sqrt_le_sqrt ht₂)
  have hK (x : ℝ) := kernel_two_sided hq.le hV hr₀.le hrt' y x
  have hbnd (x : ℝ) (hx : x ∈ Icc (-(1/2 : ℝ)) (1/2)) : A * m^ell ≤ kernelOn V r t y x := by
    have hdist : |x-c| ≤ 3/2 := (abs_sub _ _).trans (by linarith [abs_le.mpr hx])
    have hx' : |x-c| ≤ (3/2 : ℝ) * Real.sqrt t := hdist.trans
      (by simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht₁) (by norm_num : 0 ≤ (3/2 : ℝ)))
    have hL := hcomp hq hv (htime.trans_le hr.1) hrt
      (hy.trans (Real.sqrt_le_sqrt hr.1)) hx'
    rw [kernel_spatial_eq] at hL
    rw [kernelOn_eq hr₀.le hrt']
    calc
      A * m^ell = (k / Real.sqrt 2) * (m^ell * (1/2 : ℝ)^ell) := by dsimp [A]; ring
      _ ≤ (k / Real.sqrt t) * (r/t)^ell :=
        mul_le_mul hnorm hpow (by positivity) (by positivity)
      _ ≤ _ := hL
  have hKm : Measurable (fun x => kernelOn V r t y x) := by
    rw [show (fun x => kernelOn V r t y x) =
        fun x => finitePointSourceKilledHeatKernel (heatCoordinateShift 0 c V) r t (y-c) (x-c) by
      funext x; rw [kernelOn_eq hr₀.le hrt', kernel_spatial_eq]]
    exact (measurable_finitePointSourceKilledHeatKernel_joint hq.le hr₀.le hv).comp
      (measurable_const.prodMk ((measurable_id.sub measurable_const).prodMk measurable_const))
  have hi : Integrable (fun x => tent x * kernelOn V r t y x) := by
    apply (tent_integrable.const_mul (heatKernel (t-r) 0)).mono'
      (continuous_tent.measurable.mul hKm).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (tent_nonneg x) (hK x).1), mul_comm (heatKernel (t-r) 0)]
      exact mul_le_mul_of_nonneg_left ((hK x).2.trans (heatKernel_le_at_zero (sub_pos.mpr hrt') _)) (tent_nonneg x)
  calc
    A / 2 * m^ell ≤ (∫ x in Icc (-(1/2 : ℝ)) (1/2), tent x) * (A*m^ell) := by
      rw [show A/2*m^ell = (1/2 : ℝ)*(A*m^ell) by ring]
      exact mul_le_mul_of_nonneg_right tent_inner_mass (by positivity)
    _ = ∫ x in Icc (-(1/2 : ℝ)) (1/2), tent x * (A*m^ell) := by rw [integral_mul_const]
    _ ≤ ∫ x in Icc (-(1/2 : ℝ)) (1/2), tent x * kernelOn V r t y x :=
      setIntegral_mono_on (tent_integrable.mul_const _).integrableOn hi.integrableOn measurableSet_Icc
        (fun x hx => mul_le_mul_of_nonneg_left (hbnd x hx) (tent_nonneg x))
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun x => mul_nonneg (tent_nonneg x) (hK x).1)

private theorem shifted_atomic_single_base {q c y : ℝ} {V : ℝ × ℝ → ℝ}
    (hV : IsFinitePointLimit (fun b : Bool => if b then 0 else q)
      (fun b => if b then y else c) V) :
    IsPointSourceLimit q c V := by
  have hfree (r x : ℝ) : finiteHeat (fun b : Bool => if b then 0 else q)
      (fun b => if b then y else c) r x = q * heatKernel r (x-c) := by
    simp [finiteHeat]
  refine ⟨hV.1, fun r hr x => ⟨(hV.2.1 r hr x).1, ?_⟩, ?_⟩
  · simpa only [hfree] using (hV.2.1 r hr x).2.1
  · intro r hr e he
    obtain ⟨δ, hδ, hb⟩ := hV.2.2 r hr e he
    refine ⟨δ, hδ, fun {ε v} hε hlt hv => hb hε hlt ⟨hv.1, ?_⟩⟩
    intro s hs x
    have hE : finiteHeat (fun b : Bool => if b then 0 else q) (fun b => if b then y else c) ε =
        (fun x => q * heatKernel ε (x-c)) := funext (hfree ε)
    rw [hE, hfree]
    exact hv.2 s hs x

private theorem translated_macrobox_integral_lower {m ell cD cE cK t x : ℝ} (hm : 0 < m)
    (ht : 2 * m ≤ t) (hD₀ : 0 ≤ cD) (hE₀ : 0 ≤ cE) (hK₀ : 0 ≤ cK)
    (D E K : ℝ × ℝ → ℝ)
    (hi : IntegrableOn (fun p => K p * D p * E p) (Ioc 0 t ×ˢ (univ : Set ℝ))
      ((volume : Measure ℝ).prod volume))
    (hn : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict (Ioc 0 t ×ˢ (univ : Set ℝ)),
      0 ≤ K p * D p * E p)
    (hD : ∀ p ∈ Icc m (2 * m) ×ˢ Icc (x-Real.sqrt m) (x+Real.sqrt m),
      cD / Real.sqrt m ≤ D p)
    (hE : ∀ p ∈ Icc m (2 * m) ×ˢ Icc (x-Real.sqrt m) (x+Real.sqrt m),
      cE / Real.sqrt m ≤ E p)
    (hK : ∀ p ∈ Icc m (2 * m) ×ˢ Icc (x-Real.sqrt m) (x+Real.sqrt m),
      cK * m ^ ell ≤ K p) :
    2 * cK * cD * cE * (Real.sqrt m * m ^ ell) ≤
      ∫ p in Ioc 0 t ×ˢ (univ : Set ℝ), K p * D p * E p ∂((volume : Measure ℝ).prod volume) := by
  let A := Icc m (2 * m) ×ˢ Icc (x-Real.sqrt m) (x+Real.sqrt m)
  let B := Ioc 0 t ×ˢ (univ : Set ℝ)
  let ν := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let c := (cK * m ^ ell) * (cD / Real.sqrt m) * (cE / Real.sqrt m)
  have hsub : A ⊆ B := by
    intro p hp
    exact ⟨⟨hm.trans_le hp.1.1, hp.1.2.trans ht⟩, mem_univ _⟩
  have hA : MeasurableSet A := measurableSet_Icc.prod measurableSet_Icc
  have hvol : ν A = ENNReal.ofReal (m * (2 * Real.sqrt m)) := by
    dsimp [ν, A]
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hfinite : ν A < ⊤ := hvol.trans_lt ENNReal.ofReal_lt_top
  have hpoint (p : ℝ × ℝ) (hp : p ∈ A) : c ≤ K p * D p * E p := by
    have hS : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
    have hKn := (mul_nonneg hK₀ (Real.rpow_nonneg hm.le ell)).trans (hK p hp)
    have hDn := (div_nonneg hD₀ hS.le).trans (hD p hp)
    exact mul_le_mul (mul_le_mul (hK p hp) (hD p hp) (div_nonneg hD₀ hS.le) hKn)
      (hE p hp) (div_nonneg hE₀ hS.le) (mul_nonneg hKn hDn)
  calc
    _ = ∫ _p in A, c ∂ν := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol,
        ENNReal.toReal_ofReal (by positivity)]
      dsimp [c]
      field_simp [(Real.sqrt_pos.mpr hm).ne']
      rw [Real.sq_sqrt hm.le]
    _ ≤ ∫ p in A, K p * D p * E p ∂ν :=
      setIntegral_mono_on (integrableOn_const hfinite.ne) (hi.mono_set hsub) hA hpoint
    _ ≤ _ := setIntegral_mono_set hi hn hsub.eventuallyLE

set_option maxHeartbeats 650000 in
/-- The mixed macrobox lower bound at the exponent chosen for the
physical proposal upper bound. One constant works for all screened centers
in the proposal window, with the original tent in the Laplace pairing. -/
theorem physical_translated_tent_macrobox_lower (W : PhysicalBridgeDrivingLaw ν)
    {ell : ℝ} (hell : 0 ≤ ell) (hLow : PhysicalProposalCompactLower ell) :
    ∃ k > (0 : ℝ), ∀ {m t x y : ℝ}, 0 < m → 8*m ≤ t → 1 ≤ t → t ≤ 2 →
    |x| ≤ 1 → |y-x| ≤ Real.sqrt m →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ}, Measurable X → Measurable Y → 0 ≤ᵐ[μ] X → 0 ≤ᵐ[μ] Y →
    Integrable X μ → Integrable (fun w => X w * Y w) μ →
    ∀ {U : ℝ → ℝ → ℝ × ℝ → ℝ},
    (∀ r ≥ 0, ∀ s ≥ 0, IsFinitePointLimit
      (Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false r) true s)
      (fun b => if b then y else x) (U r s)) →
    let q := (Real.sqrt m)⁻¹
    (∀ r ≥ q, ∀ s ≥ 0, (∫ w, Real.exp (-(r*X w+s*Y w)) ∂μ) =
      Real.exp (-(∫ x, tent x * U r s (t,x)))) →
    k * Real.sqrt m ≤ q ^ (2*ell) * ∫ w, X w * Y w * Real.exp (-(q * X w)) ∂μ := by
  obtain ⟨cK, hcK, hLate⟩ := tested_tent_compact_lower hell hLow
  obtain ⟨cD, hcD, hEarly⟩ := SBM.SelectionProposalInitialKernel.exists_mixed_macrobox_early_kernel_lower W
  obtain ⟨M, hM, hBar⟩ := exists_pointSourceLimit_gaussianEnvelope
    (show 0 < (1/3 : ℝ) by norm_num) (by norm_num)
  refine ⟨2*cK*cD*cD*Real.exp (-(M*(∫ x, tent x))), by positivity, ?_⟩
  intro m t x y hm hmt ht₁ ht₂ hx hy Ω _ μ _ X Y hX hY hX₀ hY₀ hXi hXY U hU q hLap
  have ht := zero_lt_one.trans_le ht₁
  have hq : 0 < q := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  let V := U q 0
  have hb : IsPointSourceLimit q x V := by
    apply shifted_atomic_single_base (y := y)
    convert hU q hq.le 0 le_rfl using 1
    funext j
    cases j <;> simp
  let K := fun r x y => kernelOn V r t y x
  let D := fun r y => kernelOn V 0 r x y
  let E := fun r z => kernelOn V 0 r y z
  let I := fun p : ℝ × ℝ => semigroupWeight t tent K D p.1 p.2 * E p.1 p.2
  obtain ⟨hi, hEq⟩ := atomic_mixed_laplace_identity (i := false) (j := true) (a := q) (b := 0)
    (m := fun _ : Bool => (0 : ℝ)) (z := fun b => if b then y else x) (U := U)
    W hX hY hX₀ hY₀ hXi hXY (fun _ => le_rfl) (by decide) ht hq.le le_rfl hU tent_integrable continuous_tent.measurable tent_nonneg
    (B := 1) (fun z => by rw [Real.norm_of_nonneg (tent_nonneg z)]; exact tent_le_one z) hLap
  simp only [Bool.false_eq_true, if_false, if_true, zero_mul, add_zero] at hi hEq
  have hi' : Integrable I (sourceMeasure t) := hi
  have hk (r s y x : ℝ) (hr : 0 ≤ r) (hs : r < s) : 0 ≤ kernelOn V r s y x := by
    exact (kernel_two_sided hq.le hb hr hs y x).1
  have hI₀ (p : ℝ × ℝ) (hp : p.1 ∈ Ioc 0 t) : 0 ≤ I p := by
    unfold I
    apply mul_nonneg _ (hk 0 p.1 y p.2 le_rfl hp.1)
    rcases hp.2.lt_or_eq with hs | hs
    · rw [semigroupWeight, if_neg hs.ne]
      exact mul_nonneg (integral_nonneg fun x => mul_nonneg (tent_nonneg x)
        (hk p.1 t p.2 x hp.1.le hs)) (hk 0 p.1 x p.2 le_rfl hp.1)
    · rw [semigroupWeight, if_pos hs]
      exact mul_nonneg (tent_nonneg p.2) (hk 0 t x p.2 le_rfl ht)
  have hmeasure : sourceMeasure t =
      ((volume : Measure ℝ).prod volume).restrict (Ioc 0 t ×ˢ univ) :=
    Measure.restrict_prod_eq_prod_univ _
  have hlow : 2*cK*cD*cD*(Real.sqrt m*m^ell) ≤ ∫ p, I p ∂sourceMeasure t := by
    rw [hmeasure]
    let P := fun p : ℝ × ℝ =>
      if p.1 = t then tent p.2 else adjointPair tent (K p.1) p.2
    have he (p : ℝ × ℝ) : P p * D p.1 p.2 * E p.1 p.2 = I p := by
      unfold P I semigroupWeight
      split <;> simp_all
    simp_rw [← he]
    have hNear (p : ℝ × ℝ) (hp : p.2 ∈ Icc (x-Real.sqrt m) (x+Real.sqrt m)) : |p.2-x| ≤ Real.sqrt m :=
      abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩
    apply translated_macrobox_integral_lower (x := x) hm (by linarith) hcD.le hcD.le hcK.le
      (fun p => D p.1 p.2) (fun p => E p.1 p.2) P
    · rw [hmeasure] at hi'
      simpa only [he, IntegrableOn] using hi'
    · exact (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono
        fun p hp => by rw [he]; exact hI₀ p hp.1
    · intro p hp
      exact (hEarly hm hy hb hp.1 (hNear p hp.2)).1
    · intro p hp
      exact (hEarly hm hy hb hp.1 (hNear p hp.2)).2
    · intro p hp
      rw [show P p = adjointPair tent (K p.1) p.2 from if_neg (by linarith [hp.1.2] : p.1 ≠ t)]
      exact hLate hm hmt ht₁ ht₂ hx hb hp.1 (hNear p hp.2)
  have hLog : (∫ x, tent x * V (t,x)) ≤ M * ∫ x, tent x := by
    have hb' (z : ℝ) : V (t,z) ≤ M := by
      have hv : IsPointSourceLimit q 0 (heatCoordinateShift 0 x V) := by
        simpa only [sub_self] using hb.spatial_shift x
      have h := hBar hq.le hv t ht (z-x)
      simp only [heatCoordinateShift, add_zero, sub_add_cancel] at h
      refine h.trans ?_
      unfold pointSourceGaussianBarrier
      have he : -(1/3 : ℝ) * (z-x)^2 / t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) ht.le
      exact (mul_le_of_le_one_right (div_nonneg hM.le ht.le)
        (Real.exp_le_one_iff.mpr he)).trans (div_le_self hM.le ht₁)
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (f := fun x : ℝ => tent x * V (t,x))
      (g := fun x : ℝ => M * tent x)
      (ae_of_all _ fun x => mul_nonneg (tent_nonneg x) (hb.2.1 t ht x).1)
      (tent_integrable.const_mul M)
      (ae_of_all _ fun x => (mul_le_mul_of_nonneg_left (hb' x) (tent_nonneg x)).trans_eq (mul_comm ..))
  have hT₀ : 0 ≤ (∫ x, tent x * D t x) * (∫ x, tent x * E t x) :=
    mul_nonneg (integral_nonneg fun z => mul_nonneg (tent_nonneg z) (hk 0 t x z le_rfl ht))
      (integral_nonneg fun x => mul_nonneg (tent_nonneg x) (hk 0 t y x le_rfl ht))
  have hScale : q^(2*ell) * m^ell = 1 := by
    simpa only [q, Real.sqrt_eq_rpow, ← Real.rpow_neg hm.le] using strength_scale_mul (ell := ell) hm
  have hbox₀ : 0 ≤ 2*cK*cD*cD*(Real.sqrt m*m^ell) := by positivity
  rw [hEq]
  calc
    _ = (q^(2*ell)*m^ell) * ((2*cK*cD*cD*Real.exp (-(M*(∫ x, tent x)))) * Real.sqrt m) := by rw [hScale, one_mul]
    _ = q^(2*ell) * (Real.exp (-(M*(∫ x, tent x))) * (2*cK*cD*cD*(Real.sqrt m*m^ell))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hLog))
      (hlow.trans (le_add_of_nonneg_left hT₀)) hbox₀ (Real.exp_pos _).le) (Real.rpow_nonneg hq.le _)


end SBM.SelectionProposalPhysicalMoments
