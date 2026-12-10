import SBM.SelectionSemigroupPairing
import SBM.SelectionScreenedVariance
import Mathlib.Analysis.Calculus.Deriv.Slope

open MeasureTheory Set Filter
open scoped Topology

namespace SBM.SelectionStrengthDerivative

open SBM.SelectionScreenedVariance

/-- The space-time measure of the Duhamel source. The terminal time
is a null slice, so only strictly positive propagation lags enter. -/
noncomputable abbrev sourceMeasure (t : ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ioc 0 t)).prod volume

private theorem ae_source_time (t : ℝ) : ∀ᵐ p ∂sourceMeasure t, p.1 ∈ Ioo 0 t := by
  have hs : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 t), r ∈ Ioo 0 t := by
    rw [← Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := t))]
    exact ae_restrict_mem measurableSet_Ioo
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2
    (hs.mono fun _ hr => ae_of_all _ fun _ => hr)

/-- The free-heat majorant for the product of the two first
derivatives followed by the terminal propagation. -/
noncomputable def heatMajorant (t xi xj : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  SBM.heatKernel (t - p.1.1) (p.2 - p.1.2) *
    (SBM.heatKernel p.1.1 (p.1.2 - xj) * SBM.heatKernel p.1.1 (p.1.2 - xi))

private theorem initial_kernel_integral {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => SBM.heatKernel r 0) (Ioc 0 t) ∧
      (∫ r in Ioc 0 t, SBM.heatKernel r 0) = 2 * kernelConstant * Real.sqrt t := by
  have hpower := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (by norm_num : -1 < -(1 / 2 : ℝ)))
  have he : (fun r => SBM.heatKernel r 0) =ᵐ[volume.restrict (Ioc 0 t)]
      fun r => kernelConstant * r ^ (-(1 / 2 : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => heatKernel_zero_eq_power hr.1
  refine ⟨(hpower.const_mul kernelConstant).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul, ← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ))),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow]
  ring

/-- The full heat majorant is integrable. Integrating the terminal
heat kernel first removes its time singularity. The remaining
near-initial singularity is of order (r^{-1/2}), even for coincident
atoms. -/
theorem heatMajorant_integrable {t : ℝ} (ht : 0 < t) (xi xj : ℝ) :
    Integrable (heatMajorant t xi xj) ((sourceMeasure t).prod volume) ∧
      (∫ p, heatMajorant t xi xj p ∂(sourceMeasure t).prod volume) ≤
        2 * kernelConstant * Real.sqrt t := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  let G := fun p : ℝ × ℝ =>
    SBM.heatKernel p.1 (p.2 - xj) * SBM.heatKernel p.1 (p.2 - xi)
  let F := heatMajorant t xi xj
  have hkm (a : ℝ) : Measurable (fun p : ℝ × ℝ => SBM.heatKernel p.1 (p.2 - a)) :=
    measurable_heatKernel_pair.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))
  have hGm : Measurable G := (hkm xj).mul (hkm xi)
  have hFm : Measurable F :=
    (measurable_heatKernel_pair.comp
      ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.sub (measurable_snd.comp measurable_fst)))).mul (hGm.comp measurable_fst)
  have hg₀ (p : ℝ × ℝ) : 0 ≤ G p :=
    mul_nonneg (SBM.heatKernel_nonneg _ _) (SBM.heatKernel_nonneg _ _)
  have hf₀ (p : (ℝ × ℝ) × ℝ) : 0 ≤ F p :=
    mul_nonneg (SBM.heatKernel_nonneg _ _) (hg₀ p.1)
  have hgsec (r : ℝ) (hr : 0 < r) :
      Integrable (fun y => G (r, y)) ∧ (∫ y, G (r, y)) ≤ SBM.heatKernel r 0 := by
    let W := fun y => SBM.heatKernel r 0 * SBM.heatKernel r (xi - y)
    have hWi : Integrable W := (SBM.integrable_heatKernel_sub hr xi).const_mul _
    have hle (y : ℝ) : G (r, y) ≤ W y := by
      have hs : SBM.heatKernel r (y - xi) = SBM.heatKernel r (xi - y) := by
        rw [show y - xi = -(xi - y) by ring, SBM.heatKernel_neg]
      exact mul_le_mul (SBM.heatKernel_le_at_zero hr _) hs.le
        (SBM.heatKernel_nonneg _ _) (SBM.heatKernel_nonneg _ _)
    have hi : Integrable (fun y => G (r, y)) := hWi.mono'
      (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_of_nonneg (hg₀ (r, y))).trans_le (hle y))
    exact ⟨hi, (integral_mono hi hWi hle).trans_eq
      (by rw [show W = _ from rfl, integral_const_mul, SBM.integral_heatKernel_sub hr, mul_one])⟩
  obtain ⟨hki, hk⟩ := initial_kernel_integral ht
  have hGi : Integrable G (ν.prod volume) := by
    refine (integrable_prod_iff hGm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr => (hgsec r hr.1).1
    · have hh : (fun r => ∫ y, ‖G (r, y)‖) = fun r => ∫ y, G (r, y) :=
        funext fun r => integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg (hg₀ (r,y)))
      rw [hh]
      refine hki.mono' hGm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
      exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        (Real.norm_of_nonneg (integral_nonneg fun y => hg₀ (r,y))).trans_le (hgsec r hr.1).2
  have hsec (p : ℝ × ℝ) (hp : p.1 ∈ Ioo 0 t) :
      Integrable (fun x => F (p,x)) ∧ (∫ x, F (p,x)) = G p := by
    have hl := sub_pos.mpr hp.2
    have hs (x : ℝ) : SBM.heatKernel (t - p.1) (x - p.2) =
        SBM.heatKernel (t - p.1) (p.2 - x) := by
      rw [show x - p.2 = -(p.2 - x) by ring, SBM.heatKernel_neg]
    simp only [F, heatMajorant, hs]
    exact ⟨(SBM.integrable_heatKernel_sub hl p.2).mul_const _,
      by rw [integral_mul_const, SBM.integral_heatKernel_sub hl, one_mul]⟩
  have hFi : Integrable F ((sourceMeasure t).prod volume) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2
      ⟨(ae_source_time t).mono fun p hp => (hsec p hp).1, ?_⟩
    exact hGi.congr ((ae_source_time t).mono fun p hp => ((integral_congr_ae
      (ae_of_all _ fun x => Real.norm_of_nonneg (hf₀ (p,x)))).trans (hsec p hp).2).symm)
  refine ⟨hFi, ?_⟩
  change (∫ p, F p ∂(sourceMeasure t).prod volume) ≤ _
  rw [integral_prod F hFi, integral_congr_ae ((ae_source_time t).mono fun p hp => (hsec p hp).2),
    integral_prod G hGi]
  exact (integral_mono_ae hGi.integral_prod_left hki
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => (hgsec r hr.1).2)).trans_eq hk


/-- Turn the multiplicative Feynman--Kac comparison into an additive
error against the free-heat envelope. -/
theorem abs_sub_le_of_exp_compare {δ H a b : ℝ}
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hH : a ≤ H)
    (hlo : Real.exp (-δ) * a ≤ b) (hhi : b ≤ Real.exp δ * a) :
    |b - a| ≤ (Real.exp δ - 1) * H := by
  have hA : 1 ≤ Real.exp δ := Real.one_le_exp_iff.mpr hδ
  have hcoef : 1 - Real.exp (-δ) ≤ Real.exp δ - 1 := by
    have he : 1 - Real.exp (-δ) = (Real.exp δ - 1) / Real.exp δ := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos δ).ne']
    rw [he]
    exact div_le_self (sub_nonneg.mpr hA) hA
  refine (abs_le.mpr ⟨?_, ?_⟩).trans (mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr hA))
  · have he := mul_le_mul_of_nonneg_right hcoef ha
    nlinarith only [he, hlo]
  · linarith only [hhi]

/-- The finite kernel-source integrand at a fixed terminal time. -/
noncomputable def kernelSource (K : ℝ → ℝ → ℝ → ℝ) (A D : ℝ → ℝ → ℝ)
    (p : (ℝ × ℝ) × ℝ) : ℝ :=
  K p.1.1 p.2 p.1.2 * (A p.1.1 p.1.2 * D p.1.1 p.1.2)

private theorem measurable_kernelSource
    {K : ℝ → ℝ → ℝ → ℝ} {A D : ℝ → ℝ → ℝ}
    (hK : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2))
    (hA : Measurable (fun p : ℝ × ℝ => A p.1 p.2))
    (hD : Measurable (fun p : ℝ × ℝ => D p.1 p.2)) :
    Measurable (kernelSource K A D) := by
  let swapAxes : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) := fun p => (p.1.1, (p.2, p.1.2))
  have hs : Measurable swapAxes :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact (hK.comp hs).mul ((hA.mul hD).comp measurable_fst)

private theorem ae_prod_source_time (t : ℝ) :
    ∀ᵐ p : (ℝ × ℝ) × ℝ ∂(sourceMeasure t).prod volume, p.1.1 ∈ Ioo 0 t :=
  (Measure.ae_prod_iff_ae_ae
    (measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst))).2
      ((ae_source_time t).mono fun _ hp => ae_of_all _ fun _ => hp)

/-- Under positivity and the three Gaussian bounds, a finite
Duhamel integrand belongs to space-time (L^1). -/
theorem integrable_kernelSource {t xi xj : ℝ} (ht : 0 < t)
    {K : ℝ → ℝ → ℝ → ℝ} {A D : ℝ → ℝ → ℝ}
    (hKm : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2))
    (hAm : Measurable (fun p : ℝ × ℝ => A p.1 p.2))
    (hDm : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hK : ∀ r ∈ Ioo 0 t, ∀ x y, 0 ≤ K r x y ∧ K r x y ≤ SBM.heatKernel (t - r) (x - y))
    (hA : ∀ r ∈ Ioo 0 t, ∀ y, 0 ≤ A r y ∧ A r y ≤ SBM.heatKernel r (y - xj))
    (hD : ∀ r ∈ Ioo 0 t, ∀ y, 0 ≤ D r y ∧ D r y ≤ SBM.heatKernel r (y - xi)) :
    Integrable (kernelSource K A D) ((sourceMeasure t).prod volume) := by
  refine (heatMajorant_integrable ht xi xj).1.mono'
    (measurable_kernelSource hKm hAm hDm).aestronglyMeasurable
    ((ae_prod_source_time t).mono fun p hp => ?_)
  obtain ⟨hK₀, hK₁⟩ := hK _ hp p.2 p.1.2
  obtain ⟨hA₀, hA₁⟩ := hA _ hp p.1.2
  obtain ⟨hD₀, hD₁⟩ := hD _ hp p.1.2
  unfold kernelSource
  rw [Real.norm_of_nonneg (mul_nonneg hK₀ (mul_nonneg hA₀ hD₀))]
  exact mul_le_mul hK₁
    (mul_le_mul hA₁ hD₁ hD₀ (SBM.heatKernel_nonneg _ _))
    (mul_nonneg hA₀ hD₀) (SBM.heatKernel_nonneg _ _)

/-- The finite terminal density obtained by integrating a source
over the earlier time and its spatial coordinate. -/
noncomputable def integratedSource (t : ℝ) (F : (ℝ × ℝ) × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ p, F (p, x) ∂sourceMeasure t

theorem integratedSource_integrable {t : ℝ} {F : (ℝ × ℝ) × ℝ → ℝ}
    (hF : Integrable F ((sourceMeasure t).prod volume)) :
    Integrable (integratedSource t F) :=
  hF.integral_prod_right

/-- The (L^1) output of the terminal Duhamel map cannot exceed
the (L^1) space-time source norm. In particular it controls the
difference between two finite Duhamel integrals. -/
theorem integratedSource_norm_sub_le {t : ℝ} {F G : (ℝ × ℝ) × ℝ → ℝ}
    (hF : Integrable F ((sourceMeasure t).prod volume))
    (hG : Integrable G ((sourceMeasure t).prod volume))
    {f g : ℝ →₁[(volume : Measure ℝ)] ℝ}
    (hf : (f : ℝ → ℝ) =ᵐ[volume] integratedSource t F)
    (hg : (g : ℝ → ℝ) =ᵐ[volume] integratedSource t G) :
    ‖f - g‖ ≤ ∫ p, ‖F p - G p‖ ∂(sourceMeasure t).prod volume := by
  have hi := L1.integrable_coeFn (f - g)
  have hn : ‖f - g‖ = ∫ x, ‖(f - g) x‖ := by
    have h := Integrable.norm_toL1 ((f - g : ℝ →₁[(volume : Measure ℝ)] ℝ) : ℝ → ℝ) hi
    rw [Integrable.toL1_coeFn] at h
    exact h.trans (by
      simpa only [edist_zero_right] using
        (integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable).symm)
  let A := fun p => ‖F p - G p‖
  have hAi : Integrable A ((sourceMeasure t).prod volume) := (hF.sub hG).norm
  rw [hn, integral_prod_symm A hAi]
  refine integral_mono_ae hi.norm hAi.integral_prod_right ?_
  filter_upwards [hF.prod_left_ae, hG.prod_left_ae, hf, hg, Lp.coeFn_sub f g] with x hFx hGx hfx hgx hx
  change ‖(f - g) x‖ ≤ ∫ p, ‖F (p,x) - G (p,x)‖ ∂sourceMeasure t
  rw [hx, Pi.sub_apply, hfx, hgx, integratedSource, integratedSource, ← integral_sub hFx hGx]
  exact norm_integral_le_integral_norm _


private theorem abs_mul_sub_mul_le {a b c d H J e : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hcH : c ≤ H) (hbJ : b ≤ J)
    (h₁ : |a - c| ≤ e * H) (h₂ : |b - d| ≤ e * J) :
    |a * b - c * d| ≤ (2 * e) * (H * J) := by
  have h1 : 0 ≤ e * H := (abs_nonneg _).trans h₁
  have h2 : 0 ≤ e * J := (abs_nonneg _).trans h₂
  calc
    _ = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * b + c * |b - d| := by rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hc]
    _ ≤ (e * H) * J + H * (e * J) :=
      add_le_add ((mul_le_mul_of_nonneg_right h₁ hb).trans (mul_le_mul_of_nonneg_left hbJ h1))
        ((mul_le_mul_of_nonneg_left h₂ hc).trans (mul_le_mul_of_nonneg_right hcH h2))
    _ = _ := by ring

/-- Exact finite variation of constants implies the mixed strength
derivative in (L^1) on the admissible strength set. The comparisons
are those of the perturbed propagator and of the midpoint-potential
first quotient. The derivative and its convergence are conclusions. -/
theorem hasDerivWithinAt_mixed_strength {t xi xj C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    {S : Set ℝ} {P : ℝ → ℝ →₁[(volume : Measure ℝ)] ℝ}
    {K : ℝ → ℝ → ℝ → ℝ} {Kh : ℝ → ℝ → ℝ → ℝ → ℝ}
    {D E : ℝ → ℝ → ℝ} {Ah : ℝ → ℝ → ℝ → ℝ}
    (hKm : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2))
    (hKhm : ∀ h ∈ S \ {0}, Measurable (fun p : ℝ × (ℝ × ℝ) => Kh h p.1 p.2.1 p.2.2))
    (hDm : Measurable (fun p : ℝ × ℝ => D p.1 p.2))
    (hEm : Measurable (fun p : ℝ × ℝ => E p.1 p.2))
    (hAhm : ∀ h ∈ S \ {0}, Measurable (fun p : ℝ × ℝ => Ah h p.1 p.2))
    (hK : ∀ r ∈ Ioo 0 t, ∀ x y, 0 ≤ K r x y ∧ K r x y ≤ SBM.heatKernel (t - r) (x - y))
    (hKh : ∀ h ∈ S \ {0}, ∀ r ∈ Ioo 0 t, ∀ x y,
      0 ≤ Kh h r x y ∧ Kh h r x y ≤ SBM.heatKernel (t - r) (x - y))
    (hD : ∀ r ∈ Ioo 0 t, ∀ y, 0 ≤ D r y ∧ D r y ≤ SBM.heatKernel r (y - xi))
    (hE : ∀ r ∈ Ioo 0 t, ∀ y, 0 ≤ E r y ∧ E r y ≤ SBM.heatKernel r (y - xj))
    (hAh : ∀ h ∈ S \ {0}, ∀ r ∈ Ioo 0 t, ∀ y,
      0 ≤ Ah h r y ∧ Ah h r y ≤ SBM.heatKernel r (y - xj))
    (hKcompare : ∀ h ∈ S \ {0}, ∀ r ∈ Ioo 0 t, ∀ x y,
      Real.exp (-(C * |h|)) * K r x y ≤ Kh h r x y ∧
        Kh h r x y ≤ Real.exp (C * |h|) * K r x y)
    (hAcompare : ∀ h ∈ S \ {0}, ∀ r ∈ Ioo 0 t, ∀ y,
      Real.exp (-(C * |h|)) * E r y ≤ Ah h r y ∧ Ah h r y ≤ Real.exp (C * |h|) * E r y)
    (hfinite : ∀ h ∈ S \ {0},
      ((-slope P 0 h : ℝ →₁[(volume : Measure ℝ)] ℝ) : ℝ → ℝ) =ᵐ[volume]
        integratedSource t (kernelSource (Kh h) (Ah h) D)) :
    ∃ M : ℝ →₁[(volume : Measure ℝ)] ℝ,
      HasDerivWithinAt P (-M) S 0 ∧
      ((M : ℝ → ℝ) =ᵐ[volume] SBM.SelectionSemigroupPairing.mixedDuhamel t K D E) ∧
      ∀ h ∈ S \ {0}, ‖slope P 0 h - (-M)‖ ≤
        4 * kernelConstant * Real.sqrt t * (Real.exp (C * |h|) - 1) := by
  let F := kernelSource K E D
  let Fh := fun h => kernelSource (Kh h) (Ah h) D
  let H := heatMajorant t xi xj
  let e (h : ℝ) := Real.exp (C * |h|) - 1
  have hF : Integrable F ((sourceMeasure t).prod volume) :=
    integrable_kernelSource ht hKm hEm hDm hK hE hD
  let M := (integratedSource_integrable hF).toL1 (integratedSource t F)
  have hM : (M : ℝ → ℝ) =ᵐ[volume] integratedSource t F := Integrable.coeFn_toL1 _
  have hEQ : integratedSource t F = SBM.SelectionSemigroupPairing.mixedDuhamel t K D E := by
    funext x
    simp only [F, integratedSource, kernelSource, SBM.SelectionSemigroupPairing.mixedDuhamel,
      sourceMeasure, mul_comm (E _ _) (D _ _)]
  have herror (h : ℝ) (hh : h ∈ S \ {0}) : ‖slope P 0 h - (-M)‖ ≤
      4 * kernelConstant * Real.sqrt t * e h := by
    have hFi : Integrable (Fh h) ((sourceMeasure t).prod volume) :=
      integrable_kernelSource ht (hKhm h hh) (hAhm h hh) hDm (hKh h hh) (hAh h hh) hD
    have hd : 0 ≤ C * |h| := mul_nonneg hC (abs_nonneg _)
    have he : 0 ≤ e h := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hd)
    have hpoint : ∀ᵐ p ∂(sourceMeasure t).prod volume,
        ‖Fh h p - F p‖ ≤ (2 * e h) * H p := by
      filter_upwards [ae_prod_source_time t] with p hp
      let r := p.1.1
      let y := p.1.2
      let x := p.2
      let H₁ := SBM.heatKernel (t - r) (x - y)
      let H₂ := SBM.heatKernel r (y - xj)
      let H₃ := SBM.heatKernel r (y - xi)
      have h₁ := abs_sub_le_of_exp_compare hd (hK r hp x y).1 (hK r hp x y).2
        (hKcompare h hh r hp x y).1 (hKcompare h hh r hp x y).2
      have h₂ := abs_sub_le_of_exp_compare hd (hE r hp y).1 (hE r hp y).2
        (hAcompare h hh r hp y).1 (hAcompare h hh r hp y).2
      have hmul := abs_mul_sub_mul_le (hAh h hh r hp y).1 (hK r hp x y).1
        (hK r hp x y).2 (hAh h hh r hp y).2 h₁ h₂
      change ‖Kh h r x y * (Ah h r y * D r y) - K r x y * (E r y * D r y)‖ ≤
        (2 * e h) * (H₁ * (H₂ * H₃))
      rw [Real.norm_eq_abs, ← mul_assoc, ← mul_assoc, ← sub_mul, abs_mul,
        abs_of_nonneg (hD r hp y).1]
      exact (mul_le_mul hmul (hD r hp y).2 (hD r hp y).1
        (mul_nonneg (mul_nonneg zero_le_two he)
          (mul_nonneg (SBM.heatKernel_nonneg _ _) (SBM.heatKernel_nonneg _ _)))).trans_eq (by ring)
    obtain ⟨hHi, hHb⟩ := heatMajorant_integrable ht xi xj
    calc
      _ = ‖-(slope P 0 h - (-M))‖ := (norm_neg _).symm
      _ = ‖-slope P 0 h - M‖ := congrArg norm (by abel)
      _ ≤ ∫ p, ‖Fh h p - F p‖ ∂(sourceMeasure t).prod volume :=
        integratedSource_norm_sub_le hFi hF (hfinite h hh) hM
      _ ≤ ∫ p, (2 * e h) * H p ∂(sourceMeasure t).prod volume :=
        integral_mono_ae (hFi.sub hF).norm (hHi.const_mul _) hpoint
      _ ≤ _ := by
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left hHb (mul_nonneg zero_le_two he)).trans_eq (by ring)
  refine ⟨M, ?_, hM.mono (fun x hx => hx.trans (congrFun hEQ x)), herror⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun h => 4 * kernelConstant * Real.sqrt t * e h) := by
    dsimp [e]
    fun_prop
  have hz : Tendsto (fun h => 4 * kernelConstant * Real.sqrt t * e h)
      (𝓝[S \ {0}] 0) (𝓝 (4 * kernelConstant * Real.sqrt t * e 0)) := hc.continuousWithinAt
  simp only [e, abs_zero, mul_zero, Real.exp_zero, sub_self] at hz
  have hs : ∀ᶠ h in 𝓝[S \ {0}] (0 : ℝ), h ∈ S \ {0} := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => norm_nonneg _)
    (hs.mono herror)


/-- Retain the part of a Duhamel source after a positive restart
time. It is integrated against the same time-space measure. -/
noncomputable def afterTime (a : ℝ) (F : (ℝ × ℝ) × ℝ → ℝ) : (ℝ × ℝ) × ℝ → ℝ :=
  {p | a < p.1.1}.indicator F

/-- The cutoff representation is exactly the source integral over
the positive-start interval in the finite variation-of-constants formula. -/
theorem integratedSource_afterTime {t a : ℝ} (ha : 0 ≤ a)
    (F : (ℝ × ℝ) × ℝ → ℝ) (x : ℝ) :
    integratedSource t (afterTime a F) x =
      ∫ p, F (p,x) ∂((volume.restrict (Ioc a t)).prod volume) := by
  have hI : Ioi a ∩ Ioc 0 t = Ioc a t := by
    ext r
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha.trans_lt h.1, h.2⟩⟩
  have hm : MeasurableSet ((Ioi a) ×ˢ (univ : Set ℝ)) := measurableSet_Ioi.prod MeasurableSet.univ
  change (∫ p, afterTime a F (p, x) ∂sourceMeasure t) = _
  have hfun : (fun p => afterTime a F (p, x)) =
      ((Ioi a) ×ˢ (univ : Set ℝ)).indicator (fun p => F (p, x)) := by
    ext p
    simp [afterTime, indicator_apply, mem_prod]
  rw [hfun, integral_indicator hm, sourceMeasure, ← Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict measurableSet_Ioi, hI]

private theorem afterTime_integrable {t a : ℝ} {F : (ℝ × ℝ) × ℝ → ℝ}
    (hF : Integrable F ((sourceMeasure t).prod volume)) :
    Integrable (afterTime a F) ((sourceMeasure t).prod volume) :=
  hF.indicator (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))

/-- For a fixed nonzero strength increment, the positive-start
variation-of-constants formula gives the exact finite Duhamel
identity at zero. The surviving initial term has the archived
`(exp(C * |h| * sqrt a) - 1) / |h|` bound, and the discarded source
has vanishing (L^1) norm by dominated convergence. -/
theorem finite_source_identity_from_restart {t h C : ℝ} (ht : 0 < t)
    {F : (ℝ × ℝ) × ℝ → ℝ} (hF : Integrable F ((sourceMeasure t).prod volume))
    {Q : ℝ →₁[(volume : Measure ℝ)] ℝ}
    (hrestart : ∀ a ∈ Ioo 0 t, ∀ g : ℝ →₁[(volume : Measure ℝ)] ℝ,
      ((g : ℝ → ℝ) =ᵐ[volume] integratedSource t (afterTime a F)) →
      ‖Q - g‖ ≤ (Real.exp (C * |h| * Real.sqrt a) - 1) / |h|) :
    (Q : ℝ → ℝ) =ᵐ[volume] integratedSource t F := by
  let a (n : ℕ) : ℝ := (t / 2) * (1 / ((n : ℝ) + 1))
  have ha (n : ℕ) : a n ∈ Ioo 0 t := by
    have hden : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
    have ha' : a n ≤ t / 2 :=
      mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hden (by positivity))
    exact ⟨by dsimp [a]; positivity, ha'.trans_lt (by linarith)⟩
  have halim : Tendsto a atTop (𝓝 0) := by
    simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (t / 2)
  let G := (integratedSource_integrable hF).toL1 (integratedSource t F)
  let Gn (n : ℕ) := (integratedSource_integrable (afterTime_integrable (a := a n) hF)).toL1
    (integratedSource t (afterTime (a n) F))
  have hG : (G : ℝ → ℝ) =ᵐ[volume] integratedSource t F := Integrable.coeFn_toL1 _
  have hGn (n : ℕ) : (Gn n : ℝ → ℝ) =ᵐ[volume] integratedSource t (afterTime (a n) F) :=
    Integrable.coeFn_toL1 _
  let L (n : ℕ) := ∫ p, ‖afterTime (a n) F p - F p‖ ∂(sourceMeasure t).prod volume
  have hn (n : ℕ) : ‖Q - G‖ ≤ (Real.exp (C * |h| * Real.sqrt (a n)) - 1) / |h| + L n := by
    have h := integratedSource_norm_sub_le (afterTime_integrable (a := a n) hF) hF (hGn n) hG
    calc
      _ = ‖(Q - Gn n) + (Gn n - G)‖ := congrArg norm (by abel)
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hrestart (a n) (ha n) (Gn n) (hGn n)) h)
  have hL : Tendsto L atTop (𝓝 0) := by
    have hm (n : ℕ) : AEStronglyMeasurable (fun p => ‖afterTime (a n) F p - F p‖)
        ((sourceMeasure t).prod volume) :=
      ((afterTime_integrable (a := a n) hF).sub hF).norm.aestronglyMeasurable
    have hb (n : ℕ) : ∀ᵐ p ∂(sourceMeasure t).prod volume,
        ‖‖afterTime (a n) F p - F p‖‖ ≤ ‖F p‖ := ae_of_all _ fun p => by
      by_cases hp : a n < p.1.1
      · simp [afterTime, indicator_of_mem (show p ∈ {q : (ℝ × ℝ) × ℝ | a n < q.1.1} from hp)]
      · simp [afterTime, indicator_of_notMem (show p ∉ {q : (ℝ × ℝ) × ℝ | a n < q.1.1} from hp)]
    have hl : ∀ᵐ p ∂(sourceMeasure t).prod volume,
        Tendsto (fun n => ‖afterTime (a n) F p - F p‖) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [ae_prod_source_time t] with p hp
      have he : ∀ᶠ n in atTop, a n < p.1.1 := halim.eventually_lt_const hp.1
      exact tendsto_const_nhds.congr' (he.mono fun n hn => by
        simp [afterTime, indicator_of_mem (show p ∈ {q : (ℝ × ℝ) × ℝ | a n < q.1.1} from hn)])
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _ hm hF.norm hb hl
  have hR : Tendsto (fun n => (Real.exp (C * |h| * Real.sqrt (a n)) - 1) / |h|) atTop (𝓝 0) := by
    have hc : Continuous (fun r => (Real.exp (C * |h| * Real.sqrt r) - 1) / |h|) := by fun_prop
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, Real.exp_zero, sub_self, zero_div]
      using hc.continuousAt.tendsto.comp halim
  have hz : ‖Q - G‖ ≤ 0 := by
    apply ge_of_tendsto (by simpa only [zero_add] using hR.add hL)
    exact Eventually.of_forall hn
  have he : Q = G := sub_eq_zero.mp (norm_le_zero_iff.mp hz)
  rwa [he]

end SBM.SelectionStrengthDerivative
