import SBM.WhiteNoiseWeightLimit
import SBM.L2MeasureDomination

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The deterministic spatial Walsh integral on a fixed time interval as
a continuous linear map on spatial L². -/
noncomputable def WhiteNoise.spatialNoiseOperator (W : WhiteNoise F) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 P := by
  let J (w : Lp ℝ 2 (volume : Measure ℝ)) :=
    W.walshIntegral.integral (PredictableL2.ofSpatialWeight hs hst (Lp.stronglyMeasurable w).measurable (Lp.memLp w))
  have hAE {u v z : Lp ℝ 2 (volume : Measure ℝ)} {a b : ℝ}
      (hz : (z : ℝ → ℝ) =ᵐ[volume] fun y => a * u y + b * v y) :
      J z = a • J u + b • J v := by
    apply W.walshIntegral.linear
    have hLift : ∀ᵐ p : SpaceTime ∂intensity, z p.2 = a * u p.2 + b * v p.2 := by
      change ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)),
        z p.2 = a * u p.2 + b * v p.2
      exact (Measure.quasiMeasurePreserving_snd.ae hz).filter_mono (ae_mono Measure.restrict_le_self)
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P) (ν := intensity)).ae hLift] with p hp
    change spatialWeightIntegrand z s t p.2 =
      a * spatialWeightIntegrand u s t p.2 + b * spatialWeightIntegrand v s t p.2
    by_cases h : p.2.1 ∈ Ioc s t <;> simp [spatialWeightIntegrand, h, hp]
  let L : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := J
      map_add' := fun u v => by
        simpa using hAE (u := u) (v := v) (a := 1) (b := 1)
          ((Lp.coeFn_add u v).mono fun y h => by simpa using h)
      map_smul' := fun a u => by
        simpa using hAE (u := u) (v := u) (a := a) (b := 0)
          ((Lp.coeFn_smul a u).mono fun y h => by simpa using h) }
  refine L.mkContinuous (Real.sqrt (t - s)) (fun w => ?_)
  change ‖J w‖ ≤ _
  have hSq : ‖J w‖ ^ 2 = (t - s) * ‖w‖ ^ 2 := by
    rw [norm_sq_L2_eq_integral, norm_sq_L2_eq_integral]
    exact W.integral_sq_spatialWeight hs hst (Lp.stronglyMeasurable w).measurable (Lp.memLp w)
  have he : (Real.sqrt (t - s) * ‖w‖) ^ 2 = ‖J w‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hst), hSq]
  exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp he.symm)

set_option maxHeartbeats 400000 in
theorem WhiteNoise.spatialNoiseOperator_ae_eq_value (W : WhiteNoise F) (r : Rectangle) :
    (W.spatialNoiseOperator r.nonneg_start r.start_le_stop
      (indicatorConstLp 2 r.measurable_spatial r.finite_spatial.ne (1 : ℝ)) : Ω → ℝ)
      =ᵐ[P] W.value r := by
  let w : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 r.measurable_spatial r.finite_spatial.ne 1
  change (W.walshIntegral.integral (PredictableL2.ofSpatialWeight r.nonneg_start r.start_le_stop
    (Lp.stronglyMeasurable w).measurable (Lp.memLp w)) : Ω → ℝ) =ᵐ[P] W.value r
  have h : ∀ᵐ p : SpaceTime ∂intensity,
      w p.2 = r.spatial.indicator (fun _ => (1 : ℝ)) p.2 := by
    have hw : (w : ℝ → ℝ) =ᵐ[(volume : Measure ℝ)] r.spatial.indicator (fun _ => 1) :=
      indicatorConstLp_coeFn
    exact (Measure.quasiMeasurePreserving_snd.ae hw).filter_mono (ae_mono Measure.restrict_le_self)
  have he := W.walshIntegral.elementary r univ
    (PredictableL2.ofSpatialWeight r.nonneg_start r.start_le_stop (Lp.stronglyMeasurable w).measurable (Lp.memLp w))
    MeasurableSet.univ ?_
  · simpa only [Set.indicator_univ] using he
  · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P) (ν := intensity)).ae h] with z hz
    change spatialWeightIntegrand w r.start r.stop z.2 = _
    by_cases ht : z.2.1 ∈ Ioc r.start r.stop <;> by_cases hx : z.2.2 ∈ r.spatial <;>
      simp [spatialWeightIntegrand, Rectangle.region, ht, hx, hz]

end SBM
