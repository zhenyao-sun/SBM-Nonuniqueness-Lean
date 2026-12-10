import SBM.PrescribedMildSourceSlab
import SBM.RegularizedReplayFourFields

open MeasureTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The envelope of two replay branches agrees with both throughout
their common past. The comparison is on the original driving noise. -/
theorem RegularizedReplayState.exists_source_envelope_of_prefix
    {η T a : ℝ} (hη : 0 < η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf))
    (hU₀ : ∀ x, ∀ᵐ ω ∂P, U.field ω 0 x = f x)
    (hV₀ : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hField : ∀ r ∈ Ioc 0 a, ∀ x, (fun ω => U.field ω r x) =ᵐ[P] fun ω => V.field ω r x)
    (hControl : ∀ ω r x, r ∈ Ioc 0 a → U.control ω r x = V.control ω r x) :
    ∃ H : Field Ω,
      PrescribedRegularizedMildOn W η T f (fun ω r x => max (U.source ω r x) (V.source ω r x)) H ∧
      (∀ r ∈ Icc 0 T, ∀ x, ∀ᵐ ω ∂P, U.field ω r x ≤ H ω r x ∧ V.field ω r x ≤ H ω r x) ∧
      (∀ r ∈ Icc 0 a, ∀ x, ∀ᵐ ω ∂P, H ω r x = U.field ω r x ∧ H ω r x = V.field ω r x) := by
  let b : Field Ω := fun ω r x => U.source ω r x
  let c : Field Ω := fun ω r x => V.source ω r x
  let e : Field Ω := fun ω r x => max (b ω r x) (c ω r x)
  have hb := predictable_regularizedDriftSource η U.control U.field U.control_predictable U.field_predictable
  have hc := predictable_regularizedDriftSource η V.control V.field V.control_predictable V.field_predictable
  have hbM := hb.mono F.predictable_le le_rfl
  have hcM := hc.mono F.predictable_le le_rfl
  have he : Measurable[F.predictable] (fun p : Ω × SpaceTime => e p.1 p.2.1 p.2.2) := hb.max hc
  have hRestr : ∀ᵐ p ∂noiseProductMeasure P, p.2.1 ≤ a → b p.1 p.2.1 p.2.2 = c p.1 p.2.1 p.2.2 := by
    have hMeas : MeasurableSet {p : Ω × SpaceTime |
        p.2.1 ≤ a → b p.1 p.2.1 p.2.2 = c p.1 p.2.1 p.2.2} :=
      by
        simp only [imp_iff_not_or]
        exact (measurableSet_le measurable_snd.fst
          (measurable_const (a := a))).compl.union (measurableSet_eq_fun hbM hcM)
    apply (Measure.ae_prod_iff_ae_ae hMeas).2
    rw [Measure.ae_ae_comm hMeas]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure SpaceTime))
      (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    filter_upwards [show ∀ᵐ ω ∂P, p.1 ≤ a → U.field ω p.1 p.2 = V.field ω p.1 p.2 from
      (by
        by_cases hr : p.1 ≤ a
        · exact (hField p.1 ⟨hp.1, hr⟩ p.2).mono fun _ h _ => h
        · exact ae_of_all _ fun _ h => (hr h).elim)] with ω hω hr
    exact congrArg₂ (fun u v => u * regularizedCoeff η v)
      (hControl ω p.1 p.2 ⟨hp.1, hr⟩) (hω hr)
  obtain ⟨H, Hm, hOrd⟩ := U.exists_source_envelope hη (ha.trans_le haT) hf hBf V hU₀ hV₀
  have Hs := Hm.restrict_horizon haT
  have Hb := Hs.congr_source_on_horizon he hb
    (hRestr.mono fun p hp hr => max_eq_left (hp hr).ge)
  have Hc := Hs.congr_source_on_horizon he hc
    (hRestr.mono fun p hp hr => max_eq_right (hp hr).le)
  obtain ⟨B, hB, hFourB⟩ := U.source_fourth_moments hη.le a
  obtain ⟨C, hC, hFourC⟩ := V.source_fourth_moments hη.le a
  have Ub := U.prescribedMildOn (T := a) hf.continuous.measurable hBf hU₀
  have Vc := V.prescribedMildOn (T := a) hf.continuous.measurable hBf hV₀
  have hBU := Ub.compare_sources hη ha hf hf hBf hBf (fun _ => le_rfl) Hb hb hb hB hB
    (fun p hp => hFourB p hp.2) (fun p hp => hFourB p hp.2) (fun _ _ _ => le_rfl)
  have hCV := Vc.compare_sources hη ha hf hf hBf hBf (fun _ => le_rfl) Hc hc hc hC hC
    (fun p hp => hFourC p hp.2) (fun p hp => hFourC p hp.2) (fun _ _ _ => le_rfl)
  refine ⟨H, Hm, hOrd, fun r hr x => ?_⟩
  filter_upwards [hBU r hr x, hCV r hr x, hOrd r ⟨hr.1,hr.2.trans haT⟩ x] with ω hU hV hW
  exact ⟨le_antisymm hU hW.1, le_antisymm hV hW.2⟩

end SBM
