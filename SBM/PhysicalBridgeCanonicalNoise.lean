import SBM.CanonicalWhiteNoise
import SBM.WhiteNoiseCoordinateContinuity
import SBM.PhysicalBridgeWhiteNoiseFiniteLaw

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace SBM

/-- The white-noise time coordinate on the unit spatial interval has a
continuous version with the finite backward innovations of a Brownian bridge. -/
theorem WhiteNoise.exists_physicalBridgeDrivingLaw {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P} (W : WhiteNoise F) :
    ∃ B : PhysicalBridgeDrivingLaw P, ∀ t, B.process t =ᵐ[P] W.bridgeUnitCoordinate t := by
  have hfin : volume (Ioc (0 : ℝ) 1) < ∞ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  obtain ⟨Y, hY, he, hc⟩ := W.exists_continuous_coordinate (Ioc 0 1) measurableSet_Ioc hfin
  have he' (t : ℝ≥0) : Y t =ᵐ[P] W.bridgeUnitCoordinate t := he t
  have hz : W.bridgeUnitCoordinate 0 =ᵐ[P] 0 := by
    apply W.value_eq_zero_ae_of_null_region
    change intensity (Ioc (0 : ℝ) 0 ×ˢ Ioc (0 : ℝ) 1) = 0
    simp
  refine ⟨⟨Y, measurable_uncurry_of_continuous_of_measurable hc
    (fun t => (hY t).mono (F.filtration.le _) le_rfl), hc, (he' 0).trans hz, ?_⟩, he'⟩
  intro n t ht ht₀
  have hmesh : ∀ᵐ ω ∂P, ∀ i : Fin (n + 1), Y (t i) ω = W.bridgeUnitCoordinate (t i) ω :=
    ae_all_iff.mpr fun i => he' (t i)
  have hcongr : (fun ω i => Y (t (Fin.castSucc i)) ω -
        ((t (Fin.castSucc i) : ℝ) / (t (Fin.succ i) : ℝ)) * Y (t (Fin.succ i)) ω) =ᵐ[P]
      (fun ω i => W.bridgeUnitCoordinate (t (Fin.castSucc i)) ω -
        ((t (Fin.castSucc i) : ℝ) / (t (Fin.succ i) : ℝ)) *
          W.bridgeUnitCoordinate (t (Fin.succ i)) ω) :=
    hmesh.mono fun ω hω => funext fun i => by simp only [hω]
  rw [Measure.map_congr hcongr]
  exact W.map_bridgeUnitCoordinate_innovations t ht ht₀

/-- A Brownian driver for the physical bridge, realized on the project's
canonical completed white-noise space. -/
noncomputable def canonicalPhysicalBridgeDrivingLaw : PhysicalBridgeDrivingLaw gaussianNoiseMeasure :=
  canonicalWhiteNoise.exists_physicalBridgeDrivingLaw.choose

theorem canonicalPhysicalBridgeDrivingLaw_ae_eq_coordinate (t : ℝ≥0) :
    canonicalPhysicalBridgeDrivingLaw.process t =ᵐ[gaussianNoiseMeasure]
      canonicalWhiteNoise.bridgeUnitCoordinate t :=
  canonicalWhiteNoise.exists_physicalBridgeDrivingLaw.choose_spec t

end SBM
