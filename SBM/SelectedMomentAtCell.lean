import SBM.SelectedIncomingHeat
import SBM.SelectedRegularizedPointMoment

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSampler SBM.SelectionScreenedVariance

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Selection by an earlier event preserves the equality of the
expected terminal observation and its conditional heat pairing. -/
theorem selected_integral_eq_of_condExp {s : ℝ} {E : Set Ω}
    (hE : MeasurableSet[F.filtration s] E) {f g : Ω → ℝ} (hf : Integrable f P)
    (hCE : P[f | F.filtration s] =ᵐ[P] g) :
    (∫ ω, f ω ∂P[|E]) = ∫ ω, g ω ∂P[|E] := by
  change (∫ ω, f ω ∂((P E)⁻¹ • P.restrict E)) =
    ∫ ω, g ω ∂((P E)⁻¹ • P.restrict E)
  rw [integral_smul_measure, integral_smul_measure, ← setIntegral_condExp (F.filtration.le s) hf hE]
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae hCE)

set_option maxHeartbeats 1800000 in
/-- On an earlier measurable cell, the selected heat screen controls
the true regularized observation's conditional first and second moments. -/
theorem WhiteNoise.selected_regularized_cell_moments (W : WhiteNoise F)
    {η : ℝ} (hη : 0 ≤ η)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {s m r : ℝ} (hs : 0 < s) (hm : 0 < m) (hr : r ∈ Ioc (0 : ℝ) 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ p : SpaceTime, p.1 ≤ s + m * r →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ q > 0, q ≤ s + m * r → ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u q y ∧
      ∀ᵐ ω ∂P, u ω q y = heatFlow f q y + W.walshIntegral.integral g ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration s] E) (hEP : P E ≠ 0)
    (hInit : Integrable (fun p : Ω × ℝ => u p.1 s p.2) ((P[|E]).prod volume))
    (hPos : ∀ q ∈ Icc s (s+m*r), ∀ y, 0 ≤ᵐ[P[|E]] fun ω => u ω q y)
    {b l C : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8) (hC : 0 ≤ C)
    (X : Ω → ℝ) (x : ℝ)
    (hStart : ∀ᵐ ω ∂P[|E], Integrable (u ω s) ∧ (∀ y, 0 ≤ u ω s y) ∧
      l * m ≤ rowLocalMass m (u ω s) (X ω) ∧ rowGaussianAverage b m (u ω s) (X ω) ≤ C)
    (hDist : ∀ᵐ ω ∂P[|E], |x - X ω| ≤ 2 * Real.sqrt m) :
    let t := s + m * r
    let Q := P[|E]
    let A := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (8 * b)) * C
    let L := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-4)) * l
    Integrable (fun ω => u ω t x) Q ∧
    (∫ ω, u ω t x ∂Q) ≤ Real.sqrt m * (A * r ^ (-(1 / 2 : ℝ))) ∧
    ((1 / 2 : ℝ) ≤ r → (∀ᵐ ω ∂Q, |x - X ω| ≤ Real.sqrt m) →
      Real.sqrt m * L ≤ ∫ ω, u ω t x ∂Q) ∧
    ((1 / 2 : ℝ) ≤ r →
      Integrable (fun ω => u ω t x ^ 2) Q ∧
      (∫ ω, u ω t x ^ 2 ∂Q) ≤ m * (8 * A ^ 2 + 8 * kernelConstant * A)) := by
  intro t Q A L
  let H (ω : Ω) := heatFlow (u ω s) (t-s) x
  have hst : s < t := lt_add_of_pos_right _ (mul_pos hm hr.1)
  have hLag : t - s = m*r := by dsimp [t]; ring
  have hAm : 0 ≤ A := by dsimp [A]; positivity
  have hIntP : Integrable (fun ω => u ω t x) P :=
    ((memLp_two_iff_integrable_sq
      (hu.comp (measurable_id.prodMk (measurable_const (a := (t,x))))).aestronglyMeasurable).2
      (hU (t,x) le_rfl).1).integrable one_le_two
  have hI : Integrable (fun ω => u ω t x) Q := integrable_cond_initial_event hEP hIntP
  have hCE := W.condExp_regularized_mild_heatFlow hη hf hB u hu hs hst hM hU hmild x
  have hHI : Integrable H Q := integrable_cond_initial_event hEP
    (integrable_condExp.congr hCE)
  have hMean : (∫ ω, u ω t x ∂Q) = ∫ ω, H ω ∂Q :=
    selected_integral_eq_of_condExp hE hIntP hCE
  have hHeat : ∀ᵐ ω ∂Q, 0 ≤ H ω ∧ H ω ≤ Real.sqrt m * (A * r ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [hStart, hDist] with ω hw hd
    change 0 ≤ heatFlow (u ω s) (t - s) x ∧ _
    exact ⟨heatFlow_nonneg_of_nonneg hw.2.1 _ _, by
      simpa only [H, hLag, A] using selected_incoming_heat_upper hm hw.1 hw.2.1 hb₀ hb hr hd hw.2.2.2⟩
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  have hNormConst (K : ℝ) : (∫ _ : Ω, K ∂Q) = K := by simp
  have hUpper := (integral_mono_ae hHI (integrable_const _) (hHeat.mono fun _ h => h.2)).trans_eq
    (hNormConst _)
  refine ⟨hI, hMean.trans_le hUpper, ?_, ?_⟩
  · intro hr₂ hclose
    have hl : ∀ᵐ ω ∂Q, Real.sqrt m * L ≤ H ω := by
      filter_upwards [hStart, hclose] with ω hw hd
      simpa only [H, hLag, L] using selected_incoming_heat_lower hm hw.1 hw.2.1
        ⟨hr₂, hr.2⟩ hd hw.2.2.1
    rw [hMean, ← hNormConst (Real.sqrt m * L)]
    exact integral_mono_ae (integrable_const _) hHI hl
  · intro hr₂
    have hrpow : r ^ (-(1/2 : ℝ)) ≤ 2 := by
      rw [Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow, inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hr.1)]
      have hh : (1/2 : ℝ) ≤ Real.sqrt r := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/2)]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    let C₂ := 2 * A * Real.sqrt m
    have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
    have hB₂ : ∀ᵐ ω ∂Q, |H ω| ≤ C₂ := hHeat.mono fun ω hw => by
      rw [abs_of_nonneg hw.1]
      exact hw.2.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrpow hAm) (Real.sqrt_nonneg _)).trans_eq (by dsimp [C₂]; ring))
    obtain ⟨hMem, hSq⟩ := W.selected_regularized_point_secondMoment_le hη hf hB u hu hs hst hM
      hU hmild hE hEP hInit hPos x hC₂ hB₂
    have hFlow := W.selected_regularized_mean_profile hη hf hB u hu hs hst hM hU hmild hE hInit x
    have hMean' : (∫ ω, u ω t x ∂Q) ≤ C₂ := hMean.trans_le
      ((integral_mono_ae hHI (integrable_const _) (hB₂.mono fun ω h => (le_abs_self _).trans h)).trans_eq
        (hNormConst _))
    have hLagB : Real.sqrt (t-s) ≤ Real.sqrt m := by
      rw [hLag]
      exact Real.sqrt_le_sqrt (mul_le_of_le_one_right hm.le hr.2)
    refine ⟨hMem.integrable_sq, hSq.trans ?_⟩
    rw [← hFlow]
    have hKn : 0 ≤ kernelConstant := by unfold kernelConstant; positivity
    refine (add_le_add_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hLagB (by positivity))
        hMean' (integral_nonneg_of_ae (hPos t ⟨hst.le, le_rfl⟩ x)) (by positivity)) _).trans_eq ?_
    dsimp [C₂]
    rw [show 2 * (2 * A * Real.sqrt m) ^ 2 + 4 * kernelConstant * Real.sqrt m * (2 * A * Real.sqrt m) =
      (Real.sqrt m) ^ 2 * (8 * A ^ 2 + 8 * kernelConstant * A) by ring, Real.sq_sqrt hm.le]

end SBM
