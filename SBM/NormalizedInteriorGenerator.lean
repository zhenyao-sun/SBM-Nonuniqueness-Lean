import SBM.StoppedInteriorRate

open Filter MeasureTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

/-- The actual stopped, normalized moving generator is integrable and
has the interior power bound from the strict-survival annular mass.
The possible equality of observation time and stop disappears only
after time integration. -/
theorem normalized_stopped_interior_generator_le
    {a t m θ q b c C L B center : ℝ}
    (hm : 0 < m) (hat : a ≤ t) (hc : 0 < c) (hq : 0 ≤ q)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B) (hbq : 0 < b - q)
    {τ : Ω → ℝ} (hτ : Measurable τ)
    {D : Field Ω} {G : ℝ → ℝ → ℝ} {M V : ℝ → Ω → ℝ}
    (hDm : Measurable (fun z : Ω × SpaceTime => D z.1 z.2.1 z.2.2))
    (hGm : Measurable (fun z : SpaceTime => G z.1 z.2))
    (hMm : Measurable (fun z : Ω × ℝ => M z.2 z.1))
    (hV : ∀ r ∈ Ioc a t, Integrable (V r) Q ∧ 0 ≤ᵐ[Q] V r)
    (hVmean : ∀ r ∈ Ioc a t, (∫ ω, V r ω ∂Q) ≤ B)
    (hSpatial : ∀ r ∈ Ioc a t, ∀ᵐ ω ∂Q, Integrable (D ω r) ∧
      ∀ᵐ x ∂volume, 0 ≤ D ω r x)
    (hActive : ∀ r ∈ Ioc a t, ∀ᵐ ω ∂Q, r ≤ τ ω →
      (∫ x, D ω r x) = V r ω ∧ c * (m + (r - a)) ^ q ≤ M r ω)
    (hGen : ∀ r ∈ Ioc a t, ∀ x,
      |G r x| ≤ {x : ℝ | (m + (r - a)) ^ θ ≤ |x - center| ∧ |x - center| ≤ 2 * (m + (r - a)) ^ θ}.indicator
        (fun _ => C / (m + (r - a))) x)
    (hAnn : ∀ r ∈ Ioc a t,
      (∫ ω in {ω | r < τ ω}, (∫ x : ℝ in {x | (m + (r - a)) ^ θ ≤ |x - center| ∧
          |x - center| ≤ 2 * (m + (r - a)) ^ θ}, D ω r x) ∂Q) ≤ L * (m + (r - a)) ^ b) :
    let ν := volume.restrict (Ioc a t)
    let F (z : Ω × ℝ) := if z.2 ≤ τ z.1 then (∫ x, |G z.2 x| * D z.1 z.2 x) / M z.2 z.1 else 0
    Integrable F (Q.prod ν) ∧
      (∫ p, F p ∂Q.prod ν) ≤ C * L / (c * (b - q)) * (m + (t - a)) ^ (b - q) := by
  intro ν F
  let h (r : ℝ) := m + (r - a)
  let J (r : ℝ) := {x : ℝ | h r ^ θ ≤ |x - center| ∧ |x - center| ≤ 2 * h r ^ θ}
  let K := (C / m) / (c * m ^ q)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hF : Measurable F := by
    have hProd : Measurable (fun z : (Ω × ℝ) × ℝ => |G z.1.2 z.2| * D z.1.1 z.1.2 z.2) :=
      ((hGm.comp (measurable_fst.snd.prodMk measurable_snd)).abs).mul
        (hDm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    exact Measurable.ite (measurableSet_le measurable_snd (hτ.comp measurable_fst))
      (hProd.stronglyMeasurable.integral_prod_right'.measurable.div hMm) measurable_const
  have hJ (r : ℝ) : MeasurableSet (J r) :=
    (measurableSet_le measurable_const ((measurable_id.sub (measurable_const (a := center))).abs)).inter
      (measurableSet_le ((measurable_id.sub (measurable_const (a := center))).abs) measurable_const)
  have hNear (r : ℝ) (hr : r ∈ Ioc a t) :
      ∀ᵐ ω ∂Q, 0 ≤ F (ω, r) ∧ F (ω, r) ≤ K * V r ω ∧
        F (ω, r) ≤ if r ≤ τ ω then
          (C / h r / (c * h r ^ q)) * ∫ x in J r, D ω r x else 0 := by
    have hClock : m ≤ h r := le_add_of_nonneg_right (sub_nonneg.mpr hr.1.le)
    have hh := hm.trans_le hClock
    have hcD := mul_pos hc (Real.rpow_pos_of_pos hh q)
    have hLower := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hClock hq) hc.le
    have hBgen (x : ℝ) : |G r x| ≤ C / h r := by
      exact (hGen r hr x).trans (indicator_le_self' (fun _ _ => div_nonneg hC hh.le) _)
    have hMeasG : Measurable (G r) := hGm.comp (measurable_const.prodMk measurable_id)
    filter_upwards [hSpatial r hr, hActive r hr, (hV r hr).2] with ω hw haω hv
    by_cases hτr : r ≤ τ ω
    · obtain ⟨hMass, hM⟩ := haω hτr
      have hM₀ := hcD.trans_le hM
      have hFω : F (ω, r) = (∫ x, |G r x| * D ω r x) / M r ω := if_pos hτr
      rw [hFω, if_pos hτr]
      have hTerm : Integrable (fun x => |G r x| * D ω r x) :=
        hw.1.bdd_mul hMeasG.abs.aestronglyMeasurable ⟨C / h r, fun x => by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact hBgen x⟩
      have h₀ : 0 ≤ ∫ x, |G r x| * D ω r x :=
        integral_nonneg_of_ae (hw.2.mono fun _ hx => mul_nonneg (abs_nonneg _) hx)
      have hFull : (∫ x, |G r x| * D ω r x) ≤ (C / h r) * V r ω := by
        rw [← hMass, ← integral_const_mul]
        exact integral_mono_ae hTerm (hw.1.const_mul _) (hw.2.mono fun x hx =>
          mul_le_mul_of_nonneg_right (hBgen x) hx)
      have hArea : (∫ x, |G r x| * D ω r x) ≤ (C / h r) * ∫ x in J r, D ω r x := by
        rw [← integral_const_mul, ← integral_indicator (hJ r)]
        apply integral_mono_ae hTerm ((hw.1.const_mul _).indicator (hJ r))
        filter_upwards [hw.2] with x hx
        have hb := mul_le_mul_of_nonneg_right (hGen r hr x) hx
        by_cases hxJ : x ∈ J r
        · simpa only [J, h, indicator_of_mem hxJ] using hb
        · simpa only [J, h, indicator_of_notMem hxJ, zero_mul] using hb
      have hArea₀ : 0 ≤ ∫ x in J r, D ω r x :=
        integral_nonneg_of_ae (ae_restrict_of_ae hw.2)
      refine ⟨div_nonneg h₀ hM₀.le, ?_, ?_⟩
      · calc
          _ ≤ ((C / h r) * V r ω) / M r ω := div_le_div_of_nonneg_right hFull hM₀.le
          _ = (C / h r / M r ω) * V r ω := by ring
          _ ≤ K * V r ω := by
            apply mul_le_mul_of_nonneg_right _ hv
            dsimp only [K]
            exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hC hm hClock) hM₀.le |>.trans
              (div_le_div_of_nonneg_left (div_nonneg hC hm.le)
                (mul_pos hc (Real.rpow_pos_of_pos hm q)) (hLower.trans hM))
      · calc
          _ ≤ ((C / h r) * ∫ x in J r, D ω r x) / M r ω :=
            div_le_div_of_nonneg_right hArea hM₀.le
          _ = (C / h r / M r ω) * ∫ x in J r, D ω r x := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (div_nonneg hC hh.le) hcD hM) hArea₀
    · rw [show F (ω, r) = 0 from if_neg hτr, if_neg hτr]
      exact ⟨le_rfl, mul_nonneg hK hv, le_rfl⟩
  have hFR (r : ℝ) (hr : r ∈ Ioc a t) : Integrable (fun ω => F (ω, r)) Q := by
    refine ((hV r hr).1.const_mul K).mono'
      (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    filter_upwards [hNear r hr] with ω hw
    rw [Real.norm_of_nonneg hw.1]
    exact hw.2.1
  have hI : Integrable F (Q.prod ν) := by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).2
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono hFR, ?_⟩
    refine (integrable_const (K * B)).mono' hF.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hle := integral_mono_ae (hFR r hr).norm ((hV r hr).1.const_mul K)
      ((hNear r hr).mono fun ω hw => (Real.norm_of_nonneg hw.1).trans_le hw.2.1)
    exact hle.trans ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hVmean r hr) hK))
  refine ⟨hI, ?_⟩
  rw [integral_prod_symm _ hI]
  apply integral_interior_generator_le hm hat hc hC hL hbq hI.swap.integral_prod_left
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_selected_time_ne_stop (Q := Q) hτ (a := a) (t := t)]
    with r hr hne
  have hh : 0 < h r := add_pos hm (sub_pos.mpr hr.1)
  have hCoef : 0 ≤ C / h r / (c * h r ^ q) := by positivity
  have hSurv : MeasurableSet {ω | r < τ ω} := measurableSet_lt measurable_const hτ
  let hMajor (ω : Ω) : ℝ := if r < τ ω then
    (C / h r / (c * h r ^ q)) * ∫ x in J r, D ω r x else 0
  have hMajorI : Integrable hMajor Q := by
    -- In the application the annular mass is bounded by the same stopped mass.
    have hSec : Measurable (fun z : Ω × ℝ => D z.1 r z.2) :=
      hDm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hMobs : Measurable (fun ω => ∫ x in J r, D ω r x) :=
      hSec.stronglyMeasurable.integral_prod_right'.measurable
    refine ((hV r hr).1.const_mul (C / h r / (c * h r ^ q))).mono' ?_ ?_
    · exact (Measurable.ite hSurv (hMobs.const_mul _) measurable_const).aestronglyMeasurable
    · filter_upwards [hSpatial r hr, hActive r hr, (hV r hr).2] with ω hw he hv
      by_cases hrτ : r < τ ω
      · have h₀ : 0 ≤ ∫ x in J r, D ω r x := integral_nonneg_of_ae (ae_restrict_of_ae hw.2)
        rw [show hMajor ω = _ from if_pos hrτ, Real.norm_of_nonneg (mul_nonneg hCoef h₀)]
        exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hw.1 hw.2).trans_eq
          (he hrτ.le).1) hCoef
      · rw [show hMajor ω = 0 from if_neg hrτ, norm_zero]
        exact mul_nonneg hCoef hv
  have hA : (∫ ω, F (ω,r) ∂Q) ≤ ∫ ω, hMajor ω ∂Q := by
    apply integral_mono_ae (hFR r hr) hMajorI
    filter_upwards [hne, hNear r hr] with ω hw hf
    by_cases hrτ : r < τ ω
    · rw [show hMajor ω = _ from if_pos hrτ]
      simpa only [if_pos hrτ.le] using hf.2.2
    · have hp : ¬r ≤ τ ω := fun h => hrτ (lt_of_le_of_ne h hw)
      rw [show hMajor ω = 0 from if_neg hrτ]
      simpa only [if_neg hp] using hf.2.2
  refine hA.trans ?_
  have he : (∫ ω, hMajor ω ∂Q) = (C / h r / (c * h r ^ q)) *
      ∫ ω in {ω | r < τ ω}, (∫ x : ℝ in J r, D ω r x) ∂Q := by
    rw [← integral_const_mul, ← integral_indicator hSurv]
    rfl
  rw [he]
  refine (mul_le_mul_of_nonneg_left (hAnn r hr) hCoef).trans_eq ?_
  change (C / h r / (c * h r ^ q)) * (L * h r ^ b) = (C * L / c) * h r ^ (b - q - 1)
  rw [Real.rpow_sub hh, Real.rpow_sub hh, Real.rpow_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end SBM
