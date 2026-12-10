import SBM.RegularizedHeatConditionalMean
import SBM.SelectedWalshIsometry
import SBM.RegularizedSourceTransport

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal

namespace SBM

open private intensity_restrict_interval from SBM.WalshCrossRate

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 1700000 in
/-- The unforced reference field restarted at a selected deterministic
time has the exact noise variance on that selected law. -/
theorem WhiteNoise.selected_regularized_heat_restart (W : WhiteNoise F)
    {η : ℝ} (hη : 0 ≤ η)
    {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ p : SpaceTime, p.1 ≤ t →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ r > 0, r ≤ t → ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u r y ∧
      ∀ᵐ ω ∂P, u ω r y = heatFlow f r y + W.walshIntegral.integral g ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration s] E) (hEP : P E ≠ 0)
    (x : ℝ) :
    ∃ N : Ω → ℝ, MemLp N 2 P[|E] ∧
      (∀ᵐ ω ∂P[|E], u ω t x = heatFlow (u ω s) (t - s) x + N ω) ∧
      (∫ ω, N ω ^ 2 ∂P[|E]) =
        ∫ r in Ioc s t, ∫ y, heatKernel (t - r) (x - y) ^ 2 *
          (∫ ω, regularizedCoeff η (u ω r y) ^ 2 ∂P[|E]) := by
  obtain ⟨g, hg, he⟩ :=
    W.exists_regularized_noisePart_heat_restart hη hf hB u hu u hu hs hst hM hU hmild x
  let Q := P[|E]
  let ν := volume.restrict (Ioc s t)
  let N (ω : Ω) := W.walshProcess g t ω - W.walshProcess g s ω
  have hQ : Q ≪ P := cond_absolutelyContinuous
  have hN : MemLp N 2 Q :=
    (((W.memLp_walshProcess g t).sub (W.memLp_walshProcess g s)).restrict E).smul_measure
      (ENNReal.inv_ne_top.mpr hEP)
  refine ⟨N, hN, hQ.ae_le he, ?_⟩
  have hProd₀ : Integrable (fun p => g.val p ^ 2) (P.prod (ν.prod volume)) := by
    apply g.squareIntegrable.integrable_sq.mono_measure
    change P.prod ((volume.restrict (Ioc s t)).prod volume) ≤ P.prod intensity
    rw [← intensity_restrict_interval hs.le]
    calc
      _ = (P.prod intensity).restrict ((univ : Set Ω) ×ˢ (Ioc s t ×ˢ (univ : Set ℝ))) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      _ ≤ _ := Measure.restrict_le_self
  have hProd := integrable_cond_initial_event_prod (ν.prod volume) hEP hProd₀
  have hRate := integrable_cond_initial_event_prod ν hEP
    (g.integrable_crossRate g (s := s) (t := t) hs.le)
  rw [show (fun ω => N ω ^ 2) =
    (fun ω => (W.walshProcess g t ω - W.walshProcess g s ω) ^ 2) from rfl,
    W.selected_walsh_increment_isometry_rate hs.le hst.le hE hEP g]
  calc
    _ = ∫ ω, (∫ r, g.crossRate g ω r ∂ν) ∂Q :=
      (integral_prod_symm _ hRate).symm.trans (integral_prod _ hRate)
    _ = ∫ p, g.val p ^ 2 ∂Q.prod (ν.prod volume) := by
      rw [integral_prod _ hProd]
      apply integral_congr_ae
      filter_upwards [hProd.prod_right_ae] with ω hi
      rw [integral_prod _ hi]
      simp only [PredictableL2.crossRate, pow_two]
    _ = ∫ r in Ioc s t, ∫ y, heatKernel (t - r) (x - y) ^ 2 *
          (∫ ω, regularizedCoeff η (u ω r y) ^ 2 ∂Q) := by
      rw [integral_prod_symm _ hProd, integral_prod _ hProd.integral_prod_right]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc s t) measurableSet_Ioc] with r hr
      apply integral_congr_ae
      apply ae_of_all
      intro y
      have hv (ω : Ω) : g.val (ω,r,y) ^ 2 =
          heatKernel (t - r) (x - y) ^ 2 * regularizedCoeff η (u ω r y) ^ 2 := by
        rw [hg]
        by_cases hrt : r < t
        · simp only [regularizedConvolutionIntegrand, convolutionKernel,
            if_pos (show 0 < r ∧ r < t from ⟨hs.trans hr.1, hrt⟩), mul_pow]
        · have hrEq := le_antisymm hr.2 (le_of_not_gt hrt)
          subst r
          simp [regularizedConvolutionIntegrand, convolutionKernel, heatKernel]
      simp_rw [hv, integral_const_mul]
      rfl

end SBM
