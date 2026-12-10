import SBM.TerminalFourFieldResponse
import SBM.PrescribedRegularizedMass
import SBM.FrozenInitialConditioning

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM.TerminalFourFieldResponse

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η a T : ℝ} {f : ℝ → ℝ} {d : BoundedPredictableField F}
variable {VPlus VMinus : RegularizedReplayState W η d}

set_option maxHeartbeats 1800000 in
/-- Test the actual pointwise comparison on the surviving selected
samples. Every pairing is integrable under the reference law. -/
theorem integrated_response_order
    (R : TerminalFourFieldResponse W η a T f VPlus VMinus)
    (hη : 0 ≤ η) (hf : Measurable f) (hfI : Integrable f)
    {t H B : ℝ} (ht : t ∈ Ioc 0 T)
    (hP : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-B) B → R.plus.control z r x = 0)
    (hM : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-B) B → R.minus.control z r x = 0)
    (hFP : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-B) B → VPlus.control z r x = 0)
    (hFM : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-B) B → VMinus.control z r x = 0)
    (hPosP : ∀ x, ∀ᵐ z ∂P, 0 ≤ R.plus.field z t x)
    (hPosM : ∀ x, ∀ᵐ z ∂P, 0 ≤ R.minus.field z t x)
    (hPosF : ∀ x, ∀ᵐ z ∂P, 0 ≤ VMinus.field z t x)
    (hPosFP : ∀ x, ∀ᵐ z ∂P, 0 ≤ VPlus.field z t x)
    {E G : Set Ω} (hEP : P E ≠ 0)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (hφB : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    let P₀ := P[|E]
    let fixed (ω : Ω) := ∫ x, φ x * (VPlus.field ω t x - VMinus.field ω t x)
    let error (ω : Ω) := ∫ x, φ x * R.gap ω t x
    let actual (ω : Ω) := ∫ x, φ x * (R.plus.field ω t x - R.minus.field ω t x)
    (∫ ω in G, fixed ω ∂P₀) - (∫ ω in G, error ω ∂P₀) ≤ ∫ ω in G, actual ω ∂P₀ := by
  intro P₀ fixed error actual
  have hU := R.upperPlus_mild
  have hV := R.plus_mild
  have hX := R.upperMinus_mild
  have hY := R.frozenMinus_mild
  have b₁ := R.plus.source_predictable.max VPlus.source_predictable
  have b₂ := R.plus.source_predictable
  have b₃ := R.minus.source_predictable.max VMinus.source_predictable
  have b₄ := VMinus.source_predictable
  obtain ⟨hi₁,hi₂,hi₃,hi₄⟩ := R.source_integrability hη hP hM hFP hFM
  have hPos1 (x : ℝ) : ∀ᵐ z ∂P, 0 ≤ R.upperPlus z t x := by
    filter_upwards [hPosP x, R.plus_order t (Ioc_subset_Icc_self ht) x] with ω h₁ h₂
    exact h₁.trans h₂.1
  have hPos3 (x : ℝ) : ∀ᵐ z ∂P, 0 ≤ R.upperMinus z t x := by
    filter_upwards [hPosM x, R.minus_order t (Ioc_subset_Icc_self ht) x] with ω h₁ h₂
    exact h₁.trans h₂.1
  have hT1 := (hU.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI b₁ hi₁ hPos1).1
  have hT2 := (hV.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI b₂ hi₂ hPosP).1
  have hT3 := (hX.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI b₃ hi₃ hPos3).1
  have hT4 := (hY.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI b₄ hi₄ hPosF).1
  have hT5 := (R.frozenPlus_mild.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI VPlus.source_predictable
    (VPlus.integrableSource_of_support hη hFP).1 hPosFP).1
  have hT6 := (R.minus_mild.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI
    R.minus.source_predictable (R.minus.integrableSource_of_support hη hM).1 hPosM).1
  have hTest : AEStronglyMeasurable (fun p : Ω × ℝ => φ p.2) (P.prod volume) :=
    (hφ.comp measurable_snd).aestronglyMeasurable
  have hTestB : ∃ C : ℝ, ∀ p : Ω × ℝ, ‖φ p.2‖ ≤ C := ⟨1, fun p => by
    rw [Real.norm_of_nonneg (hφB p.2).1]
    exact (hφB p.2).2⟩
  have hFixed := ((hT5.sub hT4).bdd_mul hTest hTestB)
  have hError := (((hT1.sub hT2).add (hT3.sub hT4)).bdd_mul hTest hTestB)
  have hActual := ((hT2.sub hT6).bdd_mul hTest hTestB)
  have hFixed' : Integrable fixed P := hFixed.integral_prod_left
  have hError' : Integrable error P := hError.integral_prod_left
  have hActual' : Integrable actual P := hActual.integral_prod_left
  have hM {u : Field Ω} (hu : Measurable[F.predictable] (fun p : Ω × SpaceTime => u p.1 p.2.1 p.2.2)) :
      Measurable (fun p : Ω × ℝ => u p.1 t p.2) :=
    (hu.mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hMeas : MeasurableSet {p : Ω × ℝ |
      VPlus.field p.1 t p.2 - VMinus.field p.1 t p.2 - R.gap p.1 t p.2 ≤
        R.plus.field p.1 t p.2 - R.minus.field p.1 t p.2} :=
    measurableSet_le
      (((hM R.frozenPlus_mild.predictable).sub (hM hY.predictable)).sub
        (((hM hU.predictable).sub (hM hV.predictable)).add ((hM hX.predictable).sub (hM hY.predictable))))
      ((hM hV.predictable).sub (hM R.minus_mild.predictable))
  have hPoint := (Measure.ae_ae_comm (μ := P) (ν := volume) hMeas).2 (ae_of_all _ fun x =>
    (R.gap_bounds hη t (Ioc_subset_Icc_self ht) x).mono fun _ h => h.2.1)
  have hTested : ∀ᵐ ω ∂P, fixed ω - error ω ≤ actual ω := by
    filter_upwards [hPoint,hFixed.prod_right_ae,hError.prod_right_ae,hActual.prod_right_ae] with
      ω hω hF hD hA
    change (∫ x, φ x * (VPlus.field ω t x - VMinus.field ω t x)) -
      (∫ x, φ x * R.gap ω t x) ≤ ∫ x, φ x * (R.plus.field ω t x - R.minus.field ω t x)
    change Integrable (fun x => φ x * (VPlus.field ω t x - VMinus.field ω t x)) at hF
    change Integrable (fun x => φ x * R.gap ω t x) at hD
    change Integrable (fun x => φ x * (R.plus.field ω t x - R.minus.field ω t x)) at hA
    rw [← integral_sub hF hD]
    apply integral_mono_ae (hF.sub hD) hA
    filter_upwards [hω] with x hx
    rw [Pi.sub_apply, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hx (hφB x).1
  have hF := integrable_cond_initial_event hEP hFixed'
  have hD := integrable_cond_initial_event hEP hError'
  have hA := integrable_cond_initial_event hEP hActual'
  rw [← integral_sub hF.integrableOn hD.integrableOn]
  exact integral_mono_ae (hF.integrableOn.sub hD.integrableOn) hA.integrableOn
    (ae_restrict_of_ae (cond_absolutelyContinuous.ae_le hTested))

end SBM.TerminalFourFieldResponse
