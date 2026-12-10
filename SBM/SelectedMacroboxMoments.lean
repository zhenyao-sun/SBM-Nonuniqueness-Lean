import SBM.SelectedMomentAtCell
import SBM.SelectedRandomPointMoments
import SBM.SelectionSourceMacrobox

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSampler SBM.SelectionScreenedVariance SBM.SelectionSourceMacrobox SBM.SelectionOccupationMoments

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 2500000 in
/-- The actual unforced Walsh equation gives the complete rescaled
macrobox moments at the selected center, on its continuous version. -/
theorem WhiteNoise.selected_regularized_macrobox_moments (W : WhiteNoise F)
    {η : ℝ} (hη : 0 ≤ η)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hu₀ : ∀ ω t y, 0 ≤ u ω t y)
    {s m r y : ℝ} (hs : 0 < s) (hm : 0 < m) (hr : r ∈ Ioc (0 : ℝ) 1) (hy : |y| ≤ 2)
    {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ p : SpaceTime, p.1 ≤ s + m * r →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ q > 0, q ≤ s + m * r → ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u q x ∧
      ∀ᵐ ω ∂P, u ω q x = heatFlow f q x + W.walshIntegral.integral g ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration s] E) (hEP : P E ≠ 0)
    (hInit : Integrable (fun p : Ω × ℝ => u p.1 s p.2) (P.prod volume))
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X) {R : ℝ} (hRX : ∀ ω, |X ω| ≤ R)
    {b l C : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8) (hC : 0 ≤ C)
    (hStart : ∀ᵐ ω ∂P[|E],
      l * m ≤ rowLocalMass m (u ω s) (X ω) ∧ rowGaussianAverage b m (u ω s) (X ω) ≤ C)
    (V : Ω → ℝ → ℝ) (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ ω ∂P, Continuous (V ω)) (hV₀ : ∀ ω x, 0 ≤ V ω x)
    (hVeq : ∀ x, (fun ω => V ω x) =ᵐ[P] fun ω => u ω (s+m*r) x) :
    let Q := P[|E]
    let V' := fun ω => V ω (X ω + Real.sqrt m * y) / Real.sqrt m
    let A := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (8 * b)) * C
    let L := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-4)) * l
    Integrable V' Q ∧ (∫ ω, V' ω ∂Q) ≤ A * r ^ (-(1 / 2 : ℝ)) ∧
    ((1 / 2 : ℝ) ≤ r → MemLp V' 2 Q ∧ (∫ ω, V' ω ^ 2 ∂Q) ≤ 8 * A ^ 2 + 8 * kernelConstant * A) ∧
    ((1 / 2 : ℝ) ≤ r → |y| ≤ 1 → L ≤ ∫ ω, V' ω ∂Q) := by
  intro Q V' A L
  have ha := Real.sqrt_pos.mpr hm
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 ≤ 8 * A ^ 2 + 8 * kernelConstant * A := by unfold kernelConstant; positivity
  have hCell (E' : Set Ω) (hE' : MeasurableSet[F.filtration s] E') (hSub : E' ⊆ E)
      (hP' : P E' ≠ 0) (x : ℝ) (hDist : ∀ᵐ ω ∂P[|E'], |x-X ω| ≤ 2 * Real.sqrt m) :
      let Q' := P[|E']
      Integrable (fun ω => V ω x) Q' ∧
      (∫ ω, V ω x ∂Q') ≤ Real.sqrt m * (A * r ^ (-(1 / 2 : ℝ))) ∧
      ((1 / 2 : ℝ) ≤ r → (∀ᵐ ω ∂Q', |x-X ω| ≤ Real.sqrt m) →
        Real.sqrt m * L ≤ ∫ ω, V ω x ∂Q') ∧
      ((1 / 2 : ℝ) ≤ r → Integrable (fun ω => V ω x ^ 2) Q' ∧
        (∫ ω, V ω x ^ 2 ∂Q') ≤ m * (8 * A ^ 2 + 8 * kernelConstant * A)) := by
    intro Q'
    have hAC : Q' ≪ Q := Measure.smul_absolutelyContinuous.trans
      ((Measure.restrict_mono hSub le_rfl).absolutelyContinuous.trans
        (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))))
    have hAP : Q' ≪ P := cond_absolutelyContinuous
    have hInit' := integrable_cond_initial_event_prod volume hP' hInit
    have hStart' : ∀ᵐ ω ∂Q', Integrable (u ω s) ∧ (∀ z, 0 ≤ u ω s z) ∧
        l * m ≤ rowLocalMass m (u ω s) (X ω) ∧ rowGaussianAverage b m (u ω s) (X ω) ≤ C := by
      filter_upwards [hAP.ae_le hInit.prod_right_ae, hAC.ae_le hStart] with ω hi hScr
      exact ⟨hi, hu₀ ω s, hScr⟩
    obtain ⟨hI, hUpper, hLower, hSecond⟩ := W.selected_regularized_cell_moments hη hf hB u hu hs hm hr hM
      hU hmild hE' hP' hInit' (fun q _ z => ae_of_all _ fun ω => hu₀ ω q z)
      hb₀ hb hC X x hStart' hDist
    have he : (fun ω => V ω x) =ᵐ[Q'] fun ω => u ω (s + m * r) x := hAP.ae_le (hVeq x)
    have he₂ := he.fun_comp (fun z : ℝ => z ^ 2)
    refine ⟨hI.congr he.symm, (integral_congr_ae he).trans_le hUpper, ?_, ?_⟩
    · intro h₁ h₀
      exact (hLower h₁ h₀).trans_eq (integral_congr_ae he.symm)
    · intro h₁
      exact ⟨(hSecond h₁).1.congr he₂.symm, (integral_congr_ae he₂).trans_le (hSecond h₁).2⟩
  obtain ⟨hI, hUp, hSq, hLo⟩ := selected_random_point_moments hE hEP hX hRX ha hy
    V hVm hV hV₀ (mul_nonneg ha.le (mul_nonneg hA (Real.rpow_nonneg hr.1.le _)))
    (mul_nonneg hm.le hK) ((1 / 2 : ℝ) ≤ r) hCell
  refine ⟨hI.div_const _, ?_, ?_, ?_⟩
  · dsimp [V']
    rw [integral_div, div_le_iff₀ ha, mul_comm (A * r ^ (-(1 / 2 : ℝ))) (Real.sqrt m)]
    exact hUp
  · intro hLate
    obtain ⟨hi, hB⟩ := hSq hLate
    have hVm' : Measurable V' := (hVm.comp (measurable_id.prodMk
      ((hX.mono (F.filtration.le s) le_rfl).add measurable_const))).div_const _
    have hi' : Integrable (fun ω => V' ω ^ 2) Q := by
      simpa only [V', div_pow] using hi.div_const (Real.sqrt m ^ 2)
    refine ⟨(memLp_two_iff_integrable_sq hVm'.aestronglyMeasurable).2 hi', ?_⟩
    simp only [V', div_pow, integral_div, Real.sq_sqrt hm.le]
    rw [div_le_iff₀ hm, mul_comm (8 * A ^ 2 + 8 * kernelConstant * A) m]
    exact hB
  · intro hLate hy₁
    dsimp [V']
    rw [integral_div, le_div_iff₀ ha, mul_comm L (Real.sqrt m)]
    exact hLo hLate hy₁

end SBM
