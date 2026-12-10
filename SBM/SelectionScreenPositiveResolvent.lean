import SBM.SelectionSignedScreenKernelRestart

open MeasureTheory Set
open scoped ENNReal

namespace SBM.SelectionScreenPositiveResolvent

open SBM SBM.SelectionFiniteKernelComparison SBM.SelectionSignedScreenKernelRestart
open SBM.SelectionPhysicalScreenPerturbation SBM.SelectionScreenedVariance

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

/-- The jointly measurable, zero-extended physical kernel obeys the
unit-mass free-heat majorant at every nonnegative start. -/
theorem physical_kernelOn_domination {q c : ℝ} (hq : 0 ≤ q)
    {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V) {v : ℝ} (hv : 0 ≤ v)
    (s y x : ℝ) : 0 ≤ kernelOn V v s y x ∧ kernelOn V v s y x ≤ heatKernel (s-v) (x-y) := by
  by_cases h : v < s
  · rw [kernelOn_eq hv h]
    have hc : IsPointSourceLimit q 0 (heatCoordinateShift 0 c V) := by
      simpa only [sub_self] using hV.spatial_shift c
    have hh := finitePointSourceKilledHeatKernel_mem_Icc_free hq hv h hc (y-c) (x-c)
    simpa only [finitePointSourceKilledHeatKernel_coordinate_shift, add_zero, sub_add_cancel,
      sub_sub_sub_cancel_right] using hh
  · rw [kernelOn, if_neg (not_and_of_not_right _ h)]
    exact ⟨le_rfl, heatKernel_nonneg _ _⟩

/-- Move the nonnegative potential term to the left of the physical
mild equation. The resulting identity is in extended nonnegative
integrals and is suitable for superposing the screen's two sources. -/
theorem physical_kernel_positive_resolvent (W : PhysicalBridgeDrivingLaw ν)
    {q c : ℝ} (hq : 0 ≤ q) {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V)
    {v s : ℝ} (hv : 0 ≤ v) (y x : ℝ) :
    ENNReal.ofReal (heatKernel (s-v) (x-y)) = ENNReal.ofReal (kernelOn V v s y x) +
      ∫⁻ r in Ioo 0 s, ∫⁻ z, ENNReal.ofReal (heatKernel (s-r) (x-z) *
        (V (r,z)*kernelOn V v r y z)) := by
  let D (p : ℝ × ℝ) := kernelOn V v p.1 y p.2
  let g (p : ℝ × ℝ) := V p*D p
  have hD : Measurable D := measurable_kernelOn W hV.1
    (fun _ hr z => point_source_invSqrt_envelope hq hV hr z)
    measurable_const measurable_fst measurable_const measurable_snd
  have hg : Measurable g := hV.1.mul hD
  by_cases hvs : v < s
  · have hs := hv.trans_lt hvs
    have hmild : D (s,x) = heatKernel (s-v) (x-y) + heatDuhamel (fun p => -g p) v s x := by
      have he : D (s,x) = pointMassHeatSeries (-V) v y s x := by
        simp only [D,kernelOn_eq hv hvs,finitePointSourceKilledHeatKernel]
      rw [he]
      have h (r : ℝ) (hr : r ∈ Ioo v s) : ∀ z,
          (-V) (r,z) * pointMassHeatSeries (-V) v y r z = -g (r,z) := by
        intro z
        simp only [g,D,kernelOn_eq hv hr.1,finitePointSourceKilledHeatKernel,Pi.neg_apply,neg_mul]
      have hSource : heatDuhamel (fun p => (-V) p*pointMassHeatSeries (-V) v y p.1 p.2) v s x =
          heatDuhamel (fun p => -g p) v s x := by
        unfold heatDuhamel
        exact setIntegral_congr_fun measurableSet_Ioo fun r hr =>
          congrArg (fun f : ℝ → ℝ => heatFlow f (s-r) x) (funext (h r hr))
      rcases hv.eq_or_lt with (rfl | hv')
      · rw [pointMassHeatSeries_zero_time_mild (A := -V) hV.1.neg
          (D := q*kernelConstant) (mul_nonneg hq (inv_nonneg.mpr (Real.sqrt_nonneg _)))
          (fun r hr z => by simpa only [Pi.neg_apply,abs_neg,div_eq_mul_inv] using
            point_source_invSqrt_envelope hq hV hr z) hvs y x, sub_zero,hSource]
      · let B := (q*kernelConstant)*(Real.sqrt v)⁻¹
        have hB : 0 ≤ B := by unfold B kernelConstant; positivity
        rw [pointMassHeatSeries_mild (A := -V) hV.1.neg (y := y) hB (T := s)
          (fun r hr z => by
            rw [Pi.neg_apply,abs_neg]
            exact (point_source_invSqrt_envelope hq hV (hv'.trans hr.1) z).trans
              (mul_le_mul_of_nonneg_left
                ((inv_le_inv₀ (Real.sqrt_pos.mpr (hv'.trans hr.1)) (Real.sqrt_pos.mpr hv')).mpr
                  (Real.sqrt_le_sqrt hr.1.le)) (by unfold kernelConstant; positivity)))
          ⟨hvs,le_rfl⟩ x, hSource]
    have hpos (r : ℝ) (hr : r ∈ Ioo v s) (z : ℝ) : 0 ≤ g (r,z) :=
      mul_nonneg (hV.2.1 r (hv.trans_lt hr.1) z).1 (physical_kernelOn_domination hq hV hv r y z).1
    obtain ⟨hInner,hOuter,_⟩ := pointMassHeat_source_integrable (a := v) (s := s) (y := y) hg
      (b := fun r => (q*kernelConstant)*(Real.sqrt r)⁻¹)
      (((integrableOn_invSqrt_pos hs.le).mono_set (Ioo_subset_Ioo_left hv)).const_mul _)
      (fun r hr z => by
        rw [abs_of_nonneg (hpos r hr z)]
        exact mul_le_mul ((le_abs_self _).trans (point_source_invSqrt_envelope hq hV (hv.trans_lt hr.1) z))
          (physical_kernelOn_domination hq hV hv r y z).2
          (physical_kernelOn_domination hq hV hv r y z).1 (by unfold kernelConstant; positivity)) x
    have hNeg : heatDuhamel (fun p => -g p) v s x = -heatDuhamel g v s x := by
      simpa only [neg_one_mul] using heatDuhamel_const_mul g (-1) v s x
    have hReal : heatKernel (s-v) (x-y) = D (s,x) + heatDuhamel g v s x := by
      rw [hNeg] at hmild
      linarith
    have hposFlow : 0 ≤ᵐ[volume.restrict (Ioo v s)] (fun r => heatFlow (fun z => g (r,z)) (s-r) x) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
        change 0 ≤ heatFlow (fun z => g (r,z)) (s-r) x
        rw [heatFlow, if_pos (sub_pos.mpr hr.2)]
        exact integral_nonneg fun z => mul_nonneg (heatKernel_nonneg _ _) (hpos r hr z)
    have hOf : ENNReal.ofReal (heatDuhamel g v s x) =
        ∫⁻ r in Ioo v s, ∫⁻ z, ENNReal.ofReal (heatKernel (s-r) (x-z) * g (r,z)) := by
      unfold heatDuhamel
      rw [ofReal_integral_eq_lintegral_ofReal hOuter hposFlow]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      change ENNReal.ofReal (heatFlow (fun z => g (r,z)) (s-r) x) = _
      rw [heatFlow, if_pos (sub_pos.mpr hr.2)]
      exact ofReal_integral_eq_lintegral_ofReal (hInner r hr).1
        (ae_of_all _ fun z => mul_nonneg (heatKernel_nonneg _ _) (hpos r hr z))
    have hSet :
        (∫⁻ r in Ioo 0 s, ∫⁻ z, ENNReal.ofReal (heatKernel (s-r) (x-z) * g (r,z))) =
        ∫⁻ r in Ioo v s, ∫⁻ z, ENNReal.ofReal (heatKernel (s-r) (x-z) * g (r,z)) := by
      rw [show Ioo v s = Ioi v ∩ Ioo 0 s by
        ext r
        constructor
        · exact fun hr => ⟨hr.1, hv.trans_lt hr.1,hr.2⟩
        · exact fun hr => ⟨hr.1,hr.2.2⟩,
        ← Measure.restrict_restrict measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      by_cases hh : r ∈ Ioi v
      · rw [indicator_of_mem hh]
      · rw [indicator_of_notMem hh]
        have hz (z : ℝ) : D (r,z) = 0 := by
          change kernelOn V v r y z = 0
          rw [kernelOn,if_neg (not_and_of_not_right _ (show ¬ v < r from hh))]
        simp [g,hz]
    have hG₀ : 0 ≤ heatDuhamel g v s x := integral_nonneg_of_ae hposFlow
    change _ = ENNReal.ofReal (D (s,x)) +
      ∫⁻ r in Ioo 0 s, ∫⁻ z, ENNReal.ofReal (heatKernel (s-r) (x-z) * g (r,z))
    rw [hReal, ENNReal.ofReal_add (physical_kernelOn_domination hq hV hv s y x).1 hG₀, hOf, ← hSet]
  · have hh : kernelOn V v s y x = 0 := by simp [kernelOn,hvs]
    have hz (r : ℝ) (hr : r ∈ Ioo 0 s) (z : ℝ) :
        ENNReal.ofReal (heatKernel (s-r) (x-z) * g (r,z)) = 0 := by
      have hn : ¬v < r := not_lt_of_ge (hr.2.le.trans (le_of_not_gt hvs))
      simp [g,D,kernelOn,hn]
    rw [heatKernel, if_neg (by linarith [le_of_not_gt hvs]), hh]
    change ENNReal.ofReal 0 = ENNReal.ofReal 0 + (∫⁻ r in Ioo 0 s, ∫⁻ z, ENNReal.ofReal
      (heatKernel (s-r) (x-z) * g (r,z)))
    simp only [ENNReal.ofReal_zero,zero_add]
    calc
      _ = ∫⁻ _r in Ioo 0 s, (0 : ℝ≥0∞) := (lintegral_zero).symm
      _ = _ := setLIntegral_congr_fun measurableSet_Ioo fun r hr => by simp [hz r hr]

end SBM.SelectionScreenPositiveResolvent
