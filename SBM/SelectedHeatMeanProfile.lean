import SBM.RegularizedSelectedRestartIsometry
import SBM.SelectionScreenedVariance

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A selected conditional heat mean equals the heat flow of the
averaged selected starting profile. The joint L¹ bound licenses the
exchange of the spatial and probability integrals. -/
theorem selected_heat_mean_of_condExp
    {s t : ℝ} (hst : s < t) {u : Field Ω}
    {E : Set Ω} (hE : MeasurableSet[F.filtration s] E)
    (hInit : Integrable (fun p : Ω × ℝ => u p.1 s p.2) ((P[|E]).prod volume))
    (x : ℝ) (hI : Integrable (fun ω => u ω t x) P)
    (hCE : P[(fun ω => u ω t x) | F.filtration s] =ᵐ[P]
      fun ω => heatFlow (u ω s) (t - s) x) :
    (∫ ω, u ω t x ∂P[|E]) =
      heatFlow (fun y => ∫ ω, u ω s y ∂P[|E]) (t - s) x := by
  let Q := P[|E]
  have he : (∫ ω, u ω t x ∂Q) = ∫ ω, heatFlow (u ω s) (t - s) x ∂Q := by
    change (∫ ω, u ω t x ∂((P E)⁻¹ • P.restrict E)) =
      ∫ ω, heatFlow (u ω s) (t - s) x ∂((P E)⁻¹ • P.restrict E)
    rw [integral_smul_measure, integral_smul_measure, ← setIntegral_condExp (F.filtration.le s) hI hE]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae hCE)
  let κ (y : ℝ) := heatKernel (t - s) (x - y)
  have hLag := sub_pos.mpr hst
  have hκ : Measurable κ := (continuous_heatKernel hLag).measurable.comp (measurable_const.sub measurable_id)
  have hK (y : ℝ) : ‖κ y‖ ≤ heatKernel (t - s) 0 :=
    (Real.norm_of_nonneg (heatKernel_nonneg _ _)).trans_le (heatKernel_le_at_zero hLag _)
  have hProd : Integrable (fun p : Ω × ℝ => κ p.2 * u p.1 s p.2) (Q.prod volume) :=
    hInit.bdd_mul (hκ.comp measurable_snd).aestronglyMeasurable ⟨_, fun p => hK p.2⟩
  rw [he]
  simp only [heatFlow, if_pos hLag]
  change (∫ ω, (∫ y : ℝ, κ y * u ω s y) ∂Q) =
    ∫ y : ℝ, κ y * (∫ ω, u ω s y ∂Q)
  rw [← integral_prod _ hProd, integral_prod_symm _ hProd]
  simp only [integral_const_mul]

/-- On a selected start, the actual unforced regularized field
evolves in mean by heat flow from the selected mean profile. -/
theorem WhiteNoise.selected_regularized_mean_profile (W : WhiteNoise F)
    {η : ℝ} (hη : 0 ≤ η)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ p : SpaceTime, p.1 ≤ t →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ r > 0, r ≤ t → ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u r y ∧
      ∀ᵐ ω ∂P, u ω r y = heatFlow f r y + W.walshIntegral.integral g ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration s] E)
    (hInit : Integrable (fun p : Ω × ℝ => u p.1 s p.2) ((P[|E]).prod volume))
    (x : ℝ) :
    (∫ ω, u ω t x ∂P[|E]) =
      heatFlow (fun y => ∫ ω, u ω s y ∂P[|E]) (t - s) x := by
  have hm := hu.comp (measurable_id.prodMk (measurable_const (a := (t,x))))
  have hI := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    (hU (t,x) le_rfl).1).integrable (by norm_num)
  exact selected_heat_mean_of_condExp hst hE hInit x hI
    (W.condExp_regularized_mild_heatFlow hη hf hB u hu hs hst hM hU hmild x)

end SBM
