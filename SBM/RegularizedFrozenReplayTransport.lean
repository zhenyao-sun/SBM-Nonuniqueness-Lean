import SBM.RegularizedFrozenSourceHeat
import SBM.RegularizedReplayFourFields
import SBM.RegularizedReplayMass
import SBM.TestedFieldIntegrability

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

open private ae_time_ne from SBM.RegularizedWeakMartingale

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- After a deterministic freeze, the actual regularized replay has
the conditional heat-flow mean from its random past field. Earlier
forcing is retained in that field and no new source enters the mean. -/
theorem RegularizedReplayState.condExp_heatFlow_after_freeze
    {η : ℝ} (hη : 0 ≤ η) {f : ℝ → ℝ} (hf : Measurable f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {a s t A : ℝ} (hs : 0 < s) (has : a ≤ s) (hst : s < t)
    (hControl : ∀ ω r x, a < r → U.control ω r x = 0)
    (hSupp : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 t ×ˢ Icc (-A) A → U.control ω r y = 0) (x : ℝ) :
    P[(fun ω => U.field ω t x) | F.filtration s] =ᵐ[P] fun ω => heatFlow (U.field ω s) (t - s) x := by
  let b := U.source
  let d := driftConvolution b
  let v : Field Ω := fun ω r y => U.field ω r y - d ω r y
  have hb := predictable_regularizedDriftSource η U.control U.field U.control_predictable U.field_predictable
  have hd := F.predictable_driftConvolution b hb
  have hv := (U.field_predictable.sub hd).mono F.predictable_le le_rfl
  have hu := U.field_predictable.mono F.predictable_le le_rfl
  have hbM := hb.mono F.predictable_le le_rfl
  obtain ⟨R, hR, hU⟩ := U.moments t
  obtain ⟨_, hSrc⟩ := U.integrableSource_of_support hη hSupp
  have hMild (r : ℝ) (hr : 0 < r) (_ : r ≤ t) (y : ℝ) :
      ∃ g : PredictableL2 F, g.val = regularizedConvolutionIntegrand η U.field r y ∧
        ∀ᵐ ω ∂P, v ω r y = heatFlow f r y + W.walshIntegral.integral g ω := by
    obtain ⟨g, hg, he⟩ := U.mild r hr y
    refine ⟨g, hg, he.mono fun ω h => ?_⟩
    have h' : U.field ω r y = heatFlow f r y + W.walshIntegral.integral g ω + d ω r y := by
      simpa [BoundedPredictableField.freeHeat, hr.le, d, b] using h
    change U.field ω r y - d ω r y = _
    linarith only [h']
  have hMean := W.condExp_regularized_noisePart_heatFlow hη hf hBf v hv U.field hu hs hst hR hU hMild x
  have hl := sub_pos.mpr hst
  let φ (y : ℝ) := heatKernel (t - s) (x - y)
  have hφ : Measurable φ := (continuous_heatKernel hl).measurable.comp (measurable_const.sub measurable_id)
  have hφB (y : ℝ) : |φ y| ≤ heatKernel (t - s) 0 :=
    (abs_of_nonneg (heatKernel_nonneg _ _)).trans_le (heatKernel_le_at_zero hl _)
  have hDS : (fun ω => heatFlow (d ω s) (t - s) x) =ᵐ[P] fun ω => d ω t x := by
    filter_upwards [hSrc] with ω hω
    refine heatFlow_frozen_driftConvolution b ω hst x
      (hbM.comp (measurable_const.prodMk measurable_id)) hω ?_
    filter_upwards [ae_time_ne s] with p hp hsp
    exact mul_eq_zero_of_left (hControl ω p.1 p.2 (has.trans_lt (lt_of_le_of_ne hsp hp.symm))) _
  have hdSec := F.measurable_predictable_section hd s
  have hDsM : Measurable[F.filtration s] (fun ω => heatFlow (d ω s) (t - s) x) := by
    letI : MeasurableSpace Ω := F.filtration s
    rw [show (fun ω => heatFlow (d ω s) (t - s) x) = fun ω => ∫ y, φ y * d ω s y by
      funext ω
      exact if_pos hl]
    exact ((hφ.comp measurable_snd).mul
      hdSec).stronglyMeasurable.integral_prod_right'.measurable
  have hFirst (p : SpaceTime) (hp : p.1 ≤ t) :
      Integrable (fun ω => U.field ω p.1 p.2) P ∧ (∫ ω, |U.field ω p.1 p.2| ∂P) ≤ 1 + R := by
    have hm := hu.comp (measurable_id.prodMk (measurable_const (a := p)))
    have hSq := hU p hp
    have hi := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hSq.1).integrable (by norm_num)
    refine ⟨hi, (integral_mono hi.abs ((integrable_const (1 : ℝ)).add hSq.1) fun ω => ?_).trans ?_⟩
    · change |U.field ω p.1 p.2| ≤ 1 + U.field ω p.1 p.2 ^ 2
      nlinarith [sq_abs (U.field ω p.1 p.2), sq_nonneg (|U.field ω p.1 p.2| - 1 / 2)]
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hSq.1, integral_const, measureReal_univ_eq_one, one_smul]
      exact add_le_add_left hSq.2 1
  have hFieldInt := (ae_integrable_testedField_of_firstMoment U.field hu (hs.trans hst).le
    hFirst hφ (integrable_heatKernel_sub hl x)).1 s hst.le
  have hHeatSub : (fun ω => heatFlow (v ω s) (t - s) x) =ᵐ[P]
      fun ω => heatFlow (U.field ω s) (t - s) x - heatFlow (d ω s) (t - s) x := by
    filter_upwards [hSrc, hFieldInt] with ω hω hi
    have hdI := integrable_testedDriftConvolution hφ hφB s
      (hbM.comp (measurable_const.prodMk measurable_id)) hω
    simp_rw [heatFlow, if_pos hl]
    simpa only [φ, v, mul_sub] using integral_sub hi hdI
  obtain ⟨C, _, h4⟩ := U.source_fourth_moments hη t
  have hB₂ (p : SpaceTime) (hp : p.1 ∈ Ioo 0 t) :
      Integrable (fun ω => b ω p.1 p.2 ^ 2) P ∧ (∫ ω, b ω p.1 p.2 ^ 2 ∂P) ≤ 1 + C := by
    have hm := hbM.comp (measurable_id.prodMk (measurable_const (a := p)))
    have hFour := h4 p hp.2.le
    have hd' : Integrable (fun ω => 1 + b ω p.1 p.2 ^ 4) P := (integrable_const (1 : ℝ)).add hFour.1
    have hPt (ω : Ω) : b ω p.1 p.2 ^ 2 ≤ 1 + b ω p.1 p.2 ^ 4 := by
      nlinarith [sq_nonneg (b ω p.1 p.2 ^ 2 - 1 / 2)]
    have hi := hd'.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPt ω)
    refine ⟨hi, (integral_mono hi hd' hPt).trans ?_⟩
    rw [integral_add (integrable_const _) hFour.1, integral_const, measureReal_univ_eq_one, one_smul]
    exact add_le_add_left hFour.2 1
  have hDt := ((memLp_two_iff_integrable_sq
    (((hd.mono F.predictable_le le_rfl).comp
      (measurable_id.prodMk (measurable_const (a := (t, x)))))).aestronglyMeasurable).2
    (driftConvolution_secondMoment_bound hbM (hs.trans hst).le x hB₂).2.1).integrable (by norm_num)
  have hDs := hDt.congr hDS.symm
  have hDE := condExp_of_stronglyMeasurable (F.filtration.le s) hDsM.stronglyMeasurable hDs
  have hDtE : P[(fun ω => d ω t x) | F.filtration s] =ᵐ[P]
      fun ω => heatFlow (d ω s) (t - s) x := (condExp_congr_ae hDS.symm).trans
        (ae_of_all _ fun ω => congrFun hDE ω)
  have hAdd := condExp_sub (hFirst (t, x) le_rfl).1 hDt (F.filtration s)
  change P[(fun ω => v ω t x) | F.filtration s] =ᵐ[P] _ at hAdd
  filter_upwards [hAdd, hMean, hHeatSub, hDtE] with ω hAdd hMean hSub hDtE
  have he := hAdd.symm.trans (hMean.trans hSub)
  change P[(fun ω => U.field ω t x) | F.filtration s] ω -
    P[(fun ω => d ω t x) | F.filtration s] ω =
      heatFlow (U.field ω s) (t - s) x - heatFlow (d ω s) (t - s) x at he
  linarith only [he, hDtE]

end SBM
