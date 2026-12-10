import SBM.MeasurableProposalDensity

open MeasureTheory Set Filter
open scoped Topology

namespace SBM.SelectionSampler

open SelectionLimit

/-- The archived screening parameters at a fixed mesh. -/
structure ProposalParameters where
  depth : ℕ
  mesh : ℝ
  gaussianWeight : ℝ
  lowerScreen : ℝ
  upperScreen : ℝ
  strength : ℝ
  exponent : ℝ
  mesh_pos : 0 < mesh
  gaussianWeight_pos : 0 < gaussianWeight
  strength_pos : 0 < strength

noncomputable def ProposalParameters.rowDensity (p : ProposalParameters) (v : ℝ → ℝ) : ℝ → ℝ :=
  rowProposalDensity p.depth p.mesh p.gaussianWeight p.lowerScreen p.upperScreen p.strength p.exponent v

/-- The cumulative density on the fixed spatial proposal window. -/
noncomputable def ProposalParameters.rowCDF (p : ProposalParameters) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Iic t, p.rowDensity v x ∂spatialWindow

theorem ProposalParameters.rowCDF_eq_profile (p : ProposalParameters) (w : WeightedProfile) (t : ℝ) :
    p.rowCDF (fieldValue w) t =
      proposalCDF (screenedKernel p.depth p.mesh_pos p.gaussianWeight_pos p.strength_pos
        p.lowerScreen p.upperScreen p.exponent) w t := by
  unfold ProposalParameters.rowCDF ProposalParameters.rowDensity proposalCDF
  rw [rowProposalDensity_eq_profile]
  rfl

theorem ProposalParameters.rowCDF_congr_ae (p : ProposalParameters) {u v : ℝ → ℝ}
    (he : u =ᵐ[volume] v) : p.rowCDF u = p.rowCDF v := by
  funext t
  apply integral_congr_ae
  exact ae_restrict_of_ae (ae_restrict_of_ae
    (rowProposalDensity_congr_ae p.depth p.mesh p.gaussianWeight
      p.lowerScreen p.upperScreen p.strength p.exponent he))

theorem ProposalParameters.rowCDF_measurable_sections (p : ProposalParameters)
    {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℝ → ℝ}
    (hu : Measurable (Function.uncurry u)) (t : ℝ) : Measurable (fun ω => p.rowCDF (u ω) t) :=
  ((measurable_rowProposalDensity p.depth p.mesh p.gaussianWeight
      p.lowerScreen p.upperScreen p.strength p.exponent hu).stronglyMeasurable.integral_prod_right'
      (ν := spatialWindow.restrict (Iic t))).measurable

theorem ProposalParameters.rowCDF_mono (p : ProposalParameters) {v : ℝ → ℝ} (hv : Measurable v) :
    Monotone (p.rowCDF v) := by
  obtain ⟨hpos, hI, _⟩ := rowProposalDensity_subprobability p.depth p.mesh p.gaussianWeight
    p.lowerScreen p.upperScreen p.strength_pos p.exponent v hv
  exact fun _ _ h => setIntegral_mono_set hI.integrableOn
    (ae_of_all _ hpos) (ae_of_all _ (Iic_subset_Iic.mpr h))

theorem ProposalParameters.rowCDF_left (p : ProposalParameters) (v : ℝ → ℝ) {t : ℝ} (ht : t ≤ -1) :
    p.rowCDF v t = 0 := by
  have hnull : spatialWindow (Iic t) = 0 := by
    rw [spatialWindow, Measure.restrict_apply measurableSet_Iic]
    refine measure_mono_null ?_ (measure_singleton (-1 : ℝ))
    rintro x ⟨hx, hx'⟩
    exact mem_singleton_iff.mpr (le_antisymm (hx.trans ht) hx'.1)
  exact setIntegral_measure_zero _ hnull

theorem ProposalParameters.rowCDF_continuous (p : ProposalParameters) {v : ℝ → ℝ} (hv : Measurable v) :
    Continuous (p.rowCDF v) := by
  classical
  obtain ⟨hpos, hI, _⟩ := rowProposalDensity_subprobability p.depth p.mesh p.gaussianWeight
    p.lowerScreen p.upperScreen p.strength_pos p.exponent v hv
  rw [continuous_iff_continuousAt]
  intro t
  have he : p.rowCDF v = fun a => ∫ x, (Iic a).indicator (p.rowDensity v) x ∂spatialWindow := by
    funext a
    rw [ProposalParameters.rowCDF, integral_indicator measurableSet_Iic]
  rw [he]
  refine continuousAt_of_dominated (μ := spatialWindow)
    (F := fun a => (Iic a).indicator (p.rowDensity v))
    (bound := p.rowDensity v) ?_ ?_ hI ?_
  · exact Eventually.of_forall fun a => hI.1.indicator measurableSet_Iic
  · exact Eventually.of_forall fun a => ae_of_all _ fun x => by
      change ‖(Iic a).indicator (p.rowDensity v) x‖ ≤ p.rowDensity v x
      rw [indicator_apply]
      split
      · exact le_of_eq (Real.norm_of_nonneg (hpos x))
      · simpa only [norm_zero] using hpos x
  · have hne : ∀ᵐ x ∂spatialWindow, x ≠ t := by simp [ae_iff]
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hxt | htx
    · refine (show ContinuousAt (fun _ : ℝ => p.rowDensity v x) t from continuousAt_const).congr ?_
      filter_upwards [lt_mem_nhds hxt] with a ha
      exact (indicator_of_mem (show x ∈ Iic a from ha.le) (p.rowDensity v)).symm
    · refine (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) t from continuousAt_const).congr ?_
      filter_upwards [gt_mem_nhds htx] with a ha
      exact (indicator_of_notMem (show x ∉ Iic a from ha.not_ge) (p.rowDensity v)).symm

end SBM.SelectionSampler
