import SBM.PrescribedRegularizedMass
import SBM.HeatTestNorm

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

open private intensity_restrict_interval from SBM.WalshCrossRate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1200000 in
/-- A nonnegative prescribed field uses one predictable mass
integrand at every positive observation time. -/
theorem PrescribedRegularizedMildOn.exists_forced_mass_process
    {η T : ℝ} (hη : 0 ≤ η) (hT : 0 ≤ T) {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b u : Field Ω} (U : PrescribedRegularizedMildOn W η T f b u)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hSrc : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hPos : ∀ t ∈ Ioc 0 T, ∀ x, ∀ᵐ ω ∂P, 0 ≤ u ω t x) :
    ∃ G : PredictableL2 F, G.val = (timeCut Ω T).indicator
      (fun p => regularizedCoeff η (u p.1 p.2.1 p.2.2)) ∧
      (∀ᵐ ω ∂P, IntervalIntegrable (fun r => ∫ x, b ω r x) volume 0 T) ∧
      ∀ t ∈ Ioc 0 T, ∀ᵐ ω ∂P, (∫ x, u ω t x) =
        (∫ x, f x) + W.walshProcess G t ω + ∫ r in 0..t, ∫ x, b ω r x := by
  obtain ⟨G, hG⟩ := U.exists_mass_integrand hη hf hfI hb hSrc hPos
  have hSource {t : ℝ} (ht : 0 ≤ t) :
      ∀ᵐ ω ∂P, IntervalIntegrable (fun r => ∫ x, b ω r x) volume 0 t ∧
      (∫ p in Ioc 0 t ×ˢ (univ : Set ℝ), b ω p.1 p.2 ∂intensity) = ∫ r in 0..t, ∫ x, b ω r x := by
    filter_upwards [hSrc.prod_right_ae] with ω hω
    have hi := hω.integrableOn (s := Ioc 0 t ×ˢ (univ : Set ℝ))
    have hμ := intensity_restrict_interval (s := 0) (t := t) le_rfl
    rw [IntegrableOn, hμ] at hi
    exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hi.integral_prod_left,
      by rw [hμ, integral_prod _ hi, intervalIntegral.integral_of_le ht]⟩
  refine ⟨G, hG, (hSource hT).mono (fun _ h => h.1), ?_⟩
  intro t ht
  have hGt : (G.restrictTime t).val = (timeCut Ω t).indicator
      (fun p => regularizedCoeff η (u p.1 p.2.1 p.2.2)) := by
    funext p
    change (timeCut Ω t).indicator G.val p = _
    by_cases hp : p ∈ timeCut Ω t
    · have hp' : p ∈ timeCut Ω T := ⟨hp.1, ⟨hp.2.1.1, hp.2.1.2.trans ht.2⟩, hp.2.2⟩
      simp only [hG, indicator_of_mem hp, indicator_of_mem hp']
    · simp only [indicator_of_notMem hp]
  filter_upwards [U.mass_eq_walsh_add_source hη ht.1 ht.2 hf hfI hb hSrc (hPos t ht)
    (G.restrictTime t) hGt, W.walshProcess_ae_eq G t, hSource ht.1.le] with ω h hc hS
  change W.walshProcess G t ω = W.walshIntegral.integral (G.restrictTime t) ω at hc
  rw [h, hc, hS.2]

end SBM
