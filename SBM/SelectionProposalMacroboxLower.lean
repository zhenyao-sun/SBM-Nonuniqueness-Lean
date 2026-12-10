import SBM.SelectionProposalCommonExponent
import SBM.PointSourceBarrierMild

open MeasureTheory Set

namespace SBM.SelectionProposalPhysicalMoments

open SBM SBM.SelectionFiniteKernelComparison SBM.SelectionFinitePointMild
open SBM.SelectionLaplaceMoments SBM.SelectionSemigroupPairing SBM.SelectionStrengthDerivative

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

private theorem tested_compact_lower {ell R : ℝ} (hell : 0 ≤ ell)
    (hLow : PhysicalProposalCompactLower ell) (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : Integrable f) (hf₀ : ∀ x, 0 ≤ f x) (hfR : 0 < ∫ x in Icc (-R) R, f x) :
    ∃ cK > (0 : ℝ), ∀ {m t : ℝ}, 0 < m → 8*m ≤ t → 1 ≤ t → t ≤ 2 →
      ∀ {V : ℝ × ℝ → ℝ}, IsPointSourceLimit (Real.sqrt m)⁻¹ 0 V →
      ∀ {r y : ℝ}, r ∈ Icc m (2*m) → |y| ≤ Real.sqrt m →
        cK*m^ell ≤ adjointPair f (fun x y => kernelOn V r t y x) y := by
  obtain ⟨c, hc, hcomp⟩ := hLow R
  let A := c / Real.sqrt 2 * (1/2 : ℝ)^ell
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A * (∫ x in Icc (-R) R, f x), mul_pos hA hfR, ?_⟩
  intro m t hm hmt ht₁ ht₂ V hV r y hr hy
  let q := (Real.sqrt m)⁻¹
  have hq : 0 < q := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  have htime : (q^2)⁻¹ = m := by simp [q, inv_pow, Real.sq_sqrt hm.le]
  have hr₀ : 0 < r := hm.trans_le hr.1
  have hrt : 4*r ≤ t := by linarith only [hr.2, hmt]
  have hrt' : r < t := by linarith only [hrt, hr₀]
  have ht₀ := zero_lt_one.trans_le ht₁
  have hpow : m^ell * (1/2 : ℝ)^ell ≤ (r/t)^ell := by
    rw [← Real.mul_rpow hm.le (by norm_num : (0 : ℝ) ≤ 1/2)]
    exact Real.rpow_le_rpow (by positivity) ((le_div_iff₀ ht₀).mpr (by nlinarith [hr.1])) hell
  have hnorm : c / Real.sqrt 2 ≤ c / Real.sqrt t :=
    div_le_div_of_nonneg_left hc.le (Real.sqrt_pos.mpr ht₀) (Real.sqrt_le_sqrt ht₂)
  have hK (x : ℝ) := finitePointSourceKilledHeatKernel_mem_Icc_free hq.le hr₀.le hrt' hV y x
  have hbnd (x : ℝ) (hx : x ∈ Icc (-R) R) : A * m^ell ≤ kernelOn V r t y x := by
    rw [kernelOn_eq hr₀.le hrt']
    have hx' : |x| ≤ R * Real.sqrt t := (abs_le.mpr hx).trans
      (by simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht₁) hR)
    have hL := hcomp hq hV (htime.trans_le hr.1) hrt
      (hy.trans (Real.sqrt_le_sqrt hr.1)) hx'
    calc
      A * m^ell = (c / Real.sqrt 2) * (m^ell * (1/2 : ℝ)^ell) := by dsimp [A]; ring
      _ ≤ (c / Real.sqrt t) * (r/t)^ell :=
        mul_le_mul hnorm hpow (by positivity) (by positivity)
      _ ≤ _ := hL
  have hKm : Measurable (fun x => kernelOn V r t y x) := by
    simp only [kernelOn_eq hr₀.le hrt']
    exact (measurable_finitePointSourceKilledHeatKernel_joint hq.le hr₀.le hV).comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hi : Integrable (fun x => f x * kernelOn V r t y x) := by
    apply (hf.const_mul (heatKernel (t-r) 0)).mono' (hf.aestronglyMeasurable.mul hKm.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change ‖f x * kernelOn V r t y x‖ ≤ heatKernel (t-r) 0 * f x
      rw [kernelOn_eq hr₀.le hrt', Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hf₀ x) (hK x).1), mul_comm (heatKernel (t-r) 0)]
      exact mul_le_mul_of_nonneg_left ((hK x).2.trans (heatKernel_le_at_zero (sub_pos.mpr hrt') _)) (hf₀ x)
  calc
    (A * (∫ x in Icc (-R) R, f x)) * m^ell =
        ∫ x in Icc (-R) R, f x * (A * m^ell) := by rw [integral_mul_const]; ring
    _ ≤ ∫ x in Icc (-R) R, f x * kernelOn V r t y x :=
      setIntegral_mono_on (hf.mul_const _).integrableOn hi.integrableOn measurableSet_Icc
        (fun x hx => mul_le_mul_of_nonneg_left (hbnd x hx) (hf₀ x))
    _ ≤ _ := by
      refine setIntegral_le_integral hi (ae_of_all _ fun x => ?_)
      change 0 ≤ f x * kernelOn V r t y x
      rw [kernelOn_eq hr₀.le hrt']
      exact mul_nonneg (hf₀ x) (hK x).1

private theorem atomic_single_base {q y : ℝ} {V : ℝ × ℝ → ℝ}
    (hV : IsFinitePointLimit (fun b : Bool => if b then 0 else q)
      (fun b => if b then y else 0) V) :
    IsPointSourceLimit q 0 V := by
  have hfree (r x : ℝ) : finiteHeat (fun b : Bool => if b then 0 else q)
      (fun b => if b then y else 0) r x = q * heatKernel r x := by
    simp [finiteHeat]
  refine ⟨hV.1, fun r hr x => ⟨(hV.2.1 r hr x).1, ?_⟩, ?_⟩
  · simpa only [hfree, sub_zero] using (hV.2.1 r hr x).2.1
  · intro r hr e he
    obtain ⟨δ, hδ, hb⟩ := hV.2.2 r hr e he
    refine ⟨δ, hδ, fun {ε v} hε hlt hv => hb hε hlt ⟨hv.1, ?_⟩⟩
    intro s hs x
    have hE : finiteHeat (fun b : Bool => if b then 0 else q) (fun b => if b then y else 0) ε =
        (fun x => q * heatKernel ε x) := funext (hfree ε)
    rw [hE, hfree]
    simpa only [sub_zero] using hv.2 s hs x

set_option maxHeartbeats 650000 in
/-- The mixed macrobox lower bound at the exponent chosen for the
physical proposal upper bound. Space is centered at the screened atom. -/
theorem physical_mixed_macrobox_lower (W : PhysicalBridgeDrivingLaw ν)
    {ell R : ℝ} (hell : 0 ≤ ell) (hLow : PhysicalProposalCompactLower ell) (hR : 0 ≤ R)
    {f : ℝ → ℝ} (hf : Integrable f) (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hfR : 0 < ∫ x in Icc (-R) R, f x) {B : ℝ} (hfB : ∀ x, ‖f x‖ ≤ B) :
    ∃ c > (0 : ℝ), ∀ {m t y : ℝ}, 0 < m → 8*m ≤ t → 1 ≤ t → t ≤ 2 → |y| ≤ Real.sqrt m →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ}, Measurable X → Measurable Y → 0 ≤ᵐ[μ] X → 0 ≤ᵐ[μ] Y →
    Integrable X μ → Integrable (fun w => X w * Y w) μ →
    ∀ {U : ℝ → ℝ → ℝ × ℝ → ℝ},
    (∀ r ≥ 0, ∀ s ≥ 0, IsFinitePointLimit
      (Function.update (Function.update (fun _ : Bool => (0 : ℝ)) false r) true s)
      (fun b => if b then y else 0) (U r s)) →
    let q := (Real.sqrt m)⁻¹
    (∀ r ≥ q, ∀ s ≥ 0, (∫ w, Real.exp (-(r*X w+s*Y w)) ∂μ) =
      Real.exp (-(∫ x, f x * U r s (t,x)))) →
    c * Real.sqrt m ≤ q ^ (2*ell) * ∫ w, X w * Y w * Real.exp (-(q * X w)) ∂μ := by
  obtain ⟨cK, hcK, hLate⟩ := tested_compact_lower hell hLow hR hf hf₀ hfR
  obtain ⟨cD, hcD, hEarly⟩ := SBM.SelectionProposalInitialKernel.exists_mixed_macrobox_early_kernel_lower W
  obtain ⟨M, hM, hBar⟩ := exists_pointSourceLimit_gaussianEnvelope
    (show 0 < (1/3 : ℝ) by norm_num) (by norm_num)
  refine ⟨2*cK*cD*cD*Real.exp (-(M*(∫ x, f x))), by positivity, ?_⟩
  intro m t y hm hmt ht₁ ht₂ hy Ω _ μ _ X Y hX hY hX₀ hY₀ hXi hXY U hU q hLap
  have ht := zero_lt_one.trans_le ht₁
  have hq : 0 < q := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  let V := U q 0
  have hb : IsPointSourceLimit q 0 V := by
    apply atomic_single_base (y := y)
    convert hU q hq.le 0 le_rfl using 1
    funext j
    cases j <;> simp
  let K := fun r x y => kernelOn V r t y x
  let D := fun r y => kernelOn V 0 r 0 y
  let E := fun r z => kernelOn V 0 r y z
  let I := fun p : ℝ × ℝ => semigroupWeight t f K D p.1 p.2 * E p.1 p.2
  obtain ⟨hi, hEq⟩ := atomic_mixed_laplace_identity (i := false) (j := true) (a := q) (b := 0)
    (m := fun _ : Bool => (0 : ℝ)) (z := fun b => if b then y else 0) (U := U)
    W hX hY hX₀ hY₀ hXi hXY (fun _ => le_rfl) (by decide) ht hq.le le_rfl hU hf hfm hf₀ hfB hLap
  simp only [Bool.false_eq_true, if_false, if_true, zero_mul, add_zero] at hi hEq
  have hi' : Integrable I (sourceMeasure t) := hi
  have hk (r s y x : ℝ) (hr : 0 ≤ r) (hs : r < s) : 0 ≤ kernelOn V r s y x := by
    rw [kernelOn_eq hr hs]
    exact (finitePointSourceKilledHeatKernel_mem_Icc_free hq.le hr hs hb y x).1
  have hI₀ (p : ℝ × ℝ) (hp : p.1 ∈ Ioc 0 t) : 0 ≤ I p := by
    unfold I
    apply mul_nonneg _ (hk 0 p.1 y p.2 le_rfl hp.1)
    rcases hp.2.lt_or_eq with hs | hs
    · rw [semigroupWeight, if_neg hs.ne]
      exact mul_nonneg (integral_nonneg fun x => mul_nonneg (hf₀ x)
        (hk p.1 t p.2 x hp.1.le hs)) (hk 0 p.1 0 p.2 le_rfl hp.1)
    · rw [semigroupWeight, if_pos hs]
      exact mul_nonneg (hf₀ p.2) (hk 0 t 0 p.2 le_rfl ht)
  have hmeasure : sourceMeasure t =
      ((volume : Measure ℝ).prod volume).restrict (Ioc 0 t ×ˢ univ) :=
    Measure.restrict_prod_eq_prod_univ _
  have hlow : 2*cK*cD*cD*(Real.sqrt m*m^ell) ≤ ∫ p, I p ∂sourceMeasure t := by
    rw [hmeasure]
    let P := fun p : ℝ × ℝ =>
      if p.1 = t then f p.2 else adjointPair f (K p.1) p.2
    have he (p : ℝ × ℝ) : P p * D p.1 p.2 * E p.1 p.2 = I p := by
      unfold P I semigroupWeight
      split <;> simp_all
    simp_rw [← he]
    apply mixed_macrobox_integral_lower hm (by linarith) hcD.le hcD.le hcK.le
      (fun p => D p.1 p.2) (fun p => E p.1 p.2) P
    · rw [hmeasure] at hi'
      simpa only [he, IntegrableOn] using hi'
    · exact (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono
        fun p hp => by rw [he]; exact hI₀ p hp.1
    · intro p hp
      exact (hEarly hm (by simpa only [sub_zero] using hy) hb hp.1
        (by simpa only [sub_zero] using abs_le.mpr hp.2)).1
    · intro p hp
      exact (hEarly hm (by simpa only [sub_zero] using hy) hb hp.1
        (by simpa only [sub_zero] using abs_le.mpr hp.2)).2
    · intro p hp
      rw [show P p = adjointPair f (K p.1) p.2 from if_neg (by linarith [hp.1.2] : p.1 ≠ t)]
      exact hLate hm hmt ht₁ ht₂ hb hp.1 (abs_le.mpr hp.2)
  have hLog : (∫ x, f x * V (t,x)) ≤ M * ∫ x, f x := by
    have hb' (x : ℝ) : V (t,x) ≤ M := by
      refine (hBar hq.le hb t ht x).trans ?_
      unfold pointSourceGaussianBarrier
      have he : -(1/3 : ℝ) * x^2 / t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) ht.le
      exact (mul_le_of_le_one_right (div_nonneg hM.le ht.le)
        (Real.exp_le_one_iff.mpr he)).trans (div_le_self hM.le ht₁)
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (f := fun x : ℝ => f x * V (t,x))
      (g := fun x : ℝ => M * f x)
      (ae_of_all _ fun x => mul_nonneg (hf₀ x) (hb.2.1 t ht x).1)
      (hf.const_mul M)
      (ae_of_all _ fun x => (mul_le_mul_of_nonneg_left (hb' x) (hf₀ x)).trans_eq (mul_comm ..))
  have hT₀ : 0 ≤ (∫ x, f x * D t x) * (∫ x, f x * E t x) :=
    mul_nonneg (integral_nonneg fun x => mul_nonneg (hf₀ x) (hk 0 t 0 x le_rfl ht))
      (integral_nonneg fun x => mul_nonneg (hf₀ x) (hk 0 t y x le_rfl ht))
  have hScale : q^(2*ell) * m^ell = 1 := by
    simpa only [q, Real.sqrt_eq_rpow, ← Real.rpow_neg hm.le] using strength_scale_mul (ell := ell) hm
  have hbox₀ : 0 ≤ 2*cK*cD*cD*(Real.sqrt m*m^ell) := by positivity
  rw [hEq]
  calc
    _ = (q^(2*ell)*m^ell) * ((2*cK*cD*cD*Real.exp (-(M*(∫ x, f x)))) * Real.sqrt m) := by rw [hScale, one_mul]
    _ = q^(2*ell) * (Real.exp (-(M*(∫ x, f x))) * (2*cK*cD*cD*(Real.sqrt m*m^ell))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hLog))
      (hlow.trans (le_add_of_nonneg_left hT₀)) hbox₀ (Real.exp_pos _).le) (Real.rpow_nonneg hq.le _)

end SBM.SelectionProposalPhysicalMoments
