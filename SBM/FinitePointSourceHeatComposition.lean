import SBM.FinitePointSourceHeatRestart
import SBM.PointMassHeatKernelAction
import SBM.KilledHeatComparison

open MeasureTheory Set

namespace SBM

/-- The actual finite-potential point-mass heat kernel composes at
every positive intermediate time, including an initial time of zero. -/
theorem finitePointSourceKilledHeatKernel_comp {q a c s : ℝ} (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hac : a < c) (hcs : c < s)
    {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v) (y x : ℝ) :
    finitePointSourceKilledHeatKernel v a s y x =
      ∫ z, finitePointSourceKilledHeatKernel v c s z x *
        finitePointSourceKilledHeatKernel v a c y z := by
  have hc := ha.trans_lt hac
  let E (r z w : ℝ) := finitePointSourceKilledHeatKernel v c r w z
  let w (p : ℝ × ℝ) := finitePointSourceKilledHeatKernel v a p.1 y p.2
  let f (z : ℝ) := w (c, z)
  let u (p : ℝ × ℝ) := if c < p.1 then ∫ z, E p.1 p.2 z * f z else f p.2
  have hw : Measurable w := (measurable_finitePointSourceKilledHeatKernel_joint hq ha hv).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hf : Measurable f := hw.comp (measurable_const.prodMk measurable_id)
  have hE : Measurable (fun p : ℝ × ℝ × ℝ => E p.1 p.2.1 p.2.2) :=
    measurable_finitePointSourceKilledHeatKernel_joint hq hc.le hv
  have hu : Measurable u := by
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    · exact ((hE.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
        (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
    · exact hf.comp measurable_snd
  obtain ⟨C, hC, hW⟩ := exists_finitePointSourceKilledHeatKernel_heat_envelope
    (T := s) hq ha hv
  obtain ⟨D, hD, hEd⟩ := exists_finitePointSourceKilledHeatKernel_heat_envelope
    (a := c) (T := s) hq hc.le hv
  have hF (z : ℝ) : |f z| ≤ C * heatKernel (c - a) (z - y) := hW c ⟨hac, hcs.le⟩ y z
  have hfi : Integrable f := by
    have hi : Integrable (fun z => heatKernel (c - a) (z - y)) := by
      simp_rw [show ∀ z : ℝ, z - y = -(y - z) by intro z; ring, heatKernel_neg]
      exact integrable_heatKernel_sub (sub_pos.mpr hac) y
    exact (hi.const_mul C).mono' hf.aestronglyMeasurable (ae_of_all _ fun z => hF z)
  have hWb (r : ℝ) (hr : r ∈ Icc c s) (z : ℝ) : |w (r, z)| ≤ C * heatKernel (c - a) 0 := by
    refine (hW r ⟨hac.trans_le hr.1, hr.2⟩ y z).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact (heatKernel_le_at_zero (sub_pos.mpr (hac.trans_le hr.1)) _).trans
      (heatKernel_zero_antitone (sub_pos.mpr hac) (sub_le_sub_right hr.1 a))
  have hU (r : ℝ) (hr : r ∈ Icc c s) (z : ℝ) :
      |u (r, z)| ≤ (D + 1) * (C * heatKernel (c - a) 0) := by
    have hpos : 0 ≤ C * heatKernel (c - a) 0 := mul_nonneg hC.le (heatKernel_nonneg _ _)
    by_cases hcr : c < r
    · simp only [u, hcr, if_pos]
      calc
        _ ≤ ∫ w, |E r z w * f w| := abs_integral_le_integral_abs
        _ ≤ ∫ w, (D * (C * heatKernel (c - a) 0)) * heatKernel (r - c) (z - w) := by
          have hb (w : ℝ) : |E r z w * f w| ≤
              (D * (C * heatKernel (c - a) 0)) * heatKernel (r - c) (z - w) := by
            rw [abs_mul]
            exact (mul_le_mul (hEd r ⟨hcr, hr.2⟩ w z) (hWb c ⟨le_rfl, hcs.le⟩ w)
              (abs_nonneg _) (mul_nonneg hD.le (heatKernel_nonneg _ _))).trans_eq (by ring)
          have hi := (integrable_heatKernel_sub (sub_pos.mpr hcr) z).const_mul
            (D * (C * heatKernel (c - a) 0))
          have hm : Measurable (fun w => E r z w * f w) := (hE.comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul hf
          exact integral_mono (hi.mono' hm.aestronglyMeasurable (ae_of_all _ hb)).abs hi hb
        _ ≤ _ := by
          rw [integral_const_mul, integral_heatKernel_sub (sub_pos.mpr hcr), mul_one]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hpos
    · change |(if c < r then _ else f z)| ≤ _
      rw [if_neg hcr]
      exact (hWb c ⟨le_rfl, hcs.le⟩ z).trans (by nlinarith)
  have hWm (r : ℝ) (hr : r ∈ Icc c s) (z : ℝ) :
      w (r, z) = heatFlow f (r - c) z + heatDuhamel (fun p => -(v p * w p)) c r z := by
    rcases hr.1.eq_or_lt with he | hr'
    · subst r
      simp [f, heatDuhamel, heatFlow]
    · exact finitePointSourceKilledHeatKernel_restart hq ha hac hr' hv y z
  let B := q * heatKernel c 0
  have hB : 0 ≤ B := mul_nonneg hq (heatKernel_nonneg _ _)
  have hV (r : ℝ) (hr : c ≤ r) (z : ℝ) : v (r, z) ∈ Icc 0 B :=
    finitePointSource_potential_bound_from_positive_time hq hc hv r hr z
  have hUm (r : ℝ) (hr : r ∈ Icc c s) (z : ℝ) :
      u (r, z) = heatFlow f (r - c) z + heatDuhamel (fun p => -(v p * u p)) c r z := by
    rcases hr.1.eq_or_lt with he | hcr
    · subst r
      simp [u, heatDuhamel, heatFlow]
    let G (p : ℝ × ℝ × ℝ) := -(v (p.1, p.2.1) * E p.1 p.2.1 p.2.2)
    have hG : Measurable G := ((hv.1.comp (measurable_fst.prodMk measurable_snd.fst)).mul hE).neg
    have hGb (t : ℝ) (ht : t ∈ Ioo c r) (z w : ℝ) :
        |G (t, z, w)| ≤ (B * D) * heatKernel (t - c) (z - w) := by
      change |-(v (t, z) * E t z w)| ≤ _
      rw [abs_neg, abs_mul, abs_of_nonneg (hV t ht.1.le z).1, mul_assoc]
      exact mul_le_mul (hV t ht.1.le z).2 (hEd t ⟨ht.1, ht.2.le.trans hr.2⟩ w z)
        (abs_nonneg _) hB
    have hswap := heatDuhamel_integrated_kernel hfi hf hG hcr (mul_nonneg hB hD.le) hGb z
    have hsrc : heatDuhamel (fun p => ∫ w, G (p.1, p.2, w) * f w) c r z =
        heatDuhamel (fun p => -(v p * u p)) c r z := by
      unfold heatDuhamel
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have he : (fun z => ∫ w, G (t, z, w) * f w) = fun z => -(v (t, z) * u (t, z)) := by
        funext z
        simp only [G, u, ht.1, if_pos, neg_mul, mul_assoc, integral_neg, integral_const_mul]
      exact congrArg (fun g : ℝ → ℝ => heatFlow g (r - t) z) he
    rw [hsrc] at hswap
    have hInt (w : ℝ) : E r z w = heatKernel (r - c) (z - w) +
      heatDuhamel (fun p => G (p.1, p.2, w)) c r z :=
      finitePointSourceKilledHeatKernel_mild hq hc hcr hv w z
    have hFree : Integrable (fun w => heatKernel (r - c) (z - w) * f w) := by
      refine (hfi.abs.const_mul (heatKernel (r - c) 0)).mono' ?_ (ae_of_all _ fun w => ?_)
      · exact ((((continuous_heatKernel (sub_pos.mpr hcr)).measurable.comp
          (measurable_const.sub measurable_id)).mul hf)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _)]
        exact mul_le_mul_of_nonneg_right (heatKernel_le_at_zero (sub_pos.mpr hcr) _) (abs_nonneg _)
    have hLeft : Integrable (fun w => E r z w * f w) := by
      refine (hfi.abs.const_mul (D * heatKernel (r - c) 0)).mono' ?_ (ae_of_all _ fun w => ?_)
      · exact ((hE.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
          hf).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((hEd r ⟨hcr, hr.2⟩ w z).trans (mul_le_mul_of_nonneg_left
            (heatKernel_le_at_zero (sub_pos.mpr hcr) _) hD.le)) (abs_nonneg _)
    have hRight : Integrable (fun w => heatDuhamel (fun p => G (p.1, p.2, w)) c r z * f w) := by
      convert hLeft.sub hFree using 1
      funext w
      change heatDuhamel (fun p => G (p.1, p.2, w)) c r z * f w =
        E r z w * f w - heatKernel (r - c) (z - w) * f w
      rw [hInt]
      ring
    simp only [u, hcr, if_pos, heatFlow, sub_pos.mpr hcr, ← hswap]
    exact (integral_congr_ae (ae_of_all _ fun w => by rw [hInt, add_mul])).trans (integral_add hFree hRight)
  let δ := w - u
  let κ := B + 1
  have hδm (r : ℝ) (hr : r ∈ Icc c s) (z : ℝ) :
      δ (r, z) = heatFlow (fun _ => 0) (r - c) z + heatDuhamel (fun p => -(v p * δ p)) c r z := by
    let g₁ := -(v * w)
    let g₂ := -(v * u)
    have hb₁ (t : ℝ) (ht : t ∈ Ioo c r) (z : ℝ) :
        |g₁ (t, z)| ≤ B * (C * heatKernel (c - a) 0) := by
      simp only [g₁, Pi.neg_apply, Pi.mul_apply, abs_neg, abs_mul, abs_of_nonneg (hV t ht.1.le z).1]
      exact mul_le_mul (hV t ht.1.le z).2 (hWb t ⟨ht.1.le, ht.2.le.trans hr.2⟩ z) (abs_nonneg _) hB
    have hb₂ (t : ℝ) (ht : t ∈ Ioo c r) (z : ℝ) :
        |g₂ (t, z)| ≤ B * ((D + 1) * (C * heatKernel (c - a) 0)) := by
      simp only [g₂, Pi.neg_apply, Pi.mul_apply, abs_neg, abs_mul, abs_of_nonneg (hV t ht.1.le z).1]
      exact mul_le_mul (hV t ht.1.le z).2 (hU t ⟨ht.1.le, ht.2.le.trans hr.2⟩ z) (abs_nonneg _) hB
    have hg : (fun p => -(v p * δ p)) = fun p => g₁ p - g₂ p := by
      funext p
      simp only [δ, g₁, g₂, Pi.neg_apply, Pi.mul_apply, Pi.sub_apply]
      ring
    have hsub := heatDuhamel_sub_bounded (g := g₁) (h := g₂)
      (hv.1.mul hw).neg (hv.1.mul hu).neg hb₁ hb₂ z
    rw [hg, hsub]
    change w (r, z) - u (r, z) = _
    rw [hWm r hr, hUm r hr, show heatFlow (fun _ => 0) (r - c) z = 0 by
      unfold heatFlow; split <;> simp]
    change _ = 0 + (heatDuhamel (fun p => -(v p * w p)) c r z -
      heatDuhamel (fun p => -(v p * u p)) c r z)
    ring
  have hh := abs_mildHeat_killing_le_heatFlow (measurable_const (a := (0 : ℝ)))
    (hw.sub hu) hv.1 hcs.le (show 0 < κ by dsimp [κ]; positivity)
    (fun _ => by simp : ∀ _ : ℝ, |(0 : ℝ)| ≤ 0)
    (fun r hr z => (abs_sub _ _).trans (add_le_add (hWb r hr z) (hU r hr z)))
    (fun r hr z => ⟨(hV r hr.1.le z).1, (hV r hr.1.le z).2.trans (by dsimp [κ]; linarith)⟩)
    hδm s ⟨hcs.le, le_rfl⟩ x
  have hzero : heatFlow (fun _ => |(0 : ℝ)|) (s - c) x = 0 := by
    rw [heatFlow, if_pos (sub_pos.mpr hcs)]
    simp
  have heq := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hh.trans_eq hzero) (abs_nonneg _)))
  simpa only [w, u, f, E, hcs, if_pos] using heq

end SBM
