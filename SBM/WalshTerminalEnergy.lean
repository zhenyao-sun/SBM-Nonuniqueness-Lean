import SBM.WalshEnergy
import SBM.L2MeasureDomination

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
theorem PredictableL2.restrictTime_val_eq_of_support (g : PredictableL2 F) (t : ℝ)
    (hG : ∀ z ∉ timeCut Ω t, g.val z = 0) : (g.restrictTime t).val = g.val := by
  funext z
  change (timeCut Ω t).indicator g.val z = g.val z
  by_cases h : z ∈ timeCut Ω t
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h, hG z h]

theorem WhiteNoise.walshProcess_ae_eq_integral_of_support (W : WhiteNoise F)
    (g : PredictableL2 F) (t : ℝ) (hG : ∀ z ∉ timeCut Ω t, g.val z = 0) :
    W.walshProcess g t =ᵐ[P] (W.walshIntegral.integral g : Ω → ℝ) := by
  refine (W.walshProcess_ae_eq g t).trans ?_
  have he : W.walshIntegral.integral (g.restrictTime t) = W.walshIntegral.integral g := by
    simpa only [one_mul, zero_mul, add_zero, one_smul, zero_smul] using
      W.walshIntegral.linear 1 0 g g (g.restrictTime t)
        (ae_of_all _ fun z => by simp [g.restrictTime_val_eq_of_support t hG])
  exact EventuallyEq.of_eq (congrArg (fun x : Lp ℝ 2 P => (x : Ω → ℝ)) he)

theorem PredictableL2.integral_crossEnergy_eq_norm_sq_of_support (g : PredictableL2 F) (t : ℝ)
    (hG : ∀ z ∉ timeCut Ω t, g.val z = 0) :
    (∫ ω, g.crossEnergy g t ω ∂P) = ‖g.squareIntegrable.toLp g.val‖ ^ 2 := by
  have hInt := g.squareIntegrable.integrable_mul g.squareIntegrable
  rw [norm_sq_L2_eq_integral]
  have h₁ : (∫ z, (g.squareIntegrable.toLp g.val) z ^ 2 ∂noiseProductMeasure P) =
      ∫ z, g.val z * g.val z ∂noiseProductMeasure P := by
    apply integral_congr_ae
    filter_upwards [g.squareIntegrable.coeFn_toLp] with z hz
    simp only [hz, pow_two]
  rw [h₁]
  unfold PredictableL2.crossEnergy
  rw [g.restrictTime_val_eq_of_support t hG]
  exact (integral_prod (fun z => g.val z * g.val z) hInt).symm

/-- The square martingale starting at zero determines the terminal
L² energy of the tested drift. -/
theorem tested_terminal_energy_of_squareMartingale
    {X C : ℝ≥0 → Ω → ℝ} {H : ℝ≥0}
    (hX : MemLp (X H) 2 P) (hX₀ : X 0 =ᵐ[P] fun _ => 0)
    (hC₀ : C 0 =ᵐ[P] fun _ => 0) (hCH : Integrable (C H) P)
    (hM : Martingale (fun t ω => X t ω ^ 2 - C t ω) F.nonnegativeFiltration P) :
    ‖hX.toLp (X H)‖ ^ 2 = ∫ ω, C H ω ∂P := by
  have he := hM.setIntegral_eq (zero_le H)
    (s := (univ : Set Ω)) (MeasurableSet.univ : MeasurableSet[F.nonnegativeFiltration 0] univ)
  simp only [setIntegral_univ] at he
  have hZero : (fun ω => X 0 ω ^ 2 - C 0 ω) =ᵐ[P] fun _ => 0 := by
    filter_upwards [hX₀, hC₀] with ω hx hc
    simp only [hx, hc, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  rw [integral_congr_ae hZero, integral_zero] at he
  have hi : Integrable (fun ω => X H ω ^ 2) P := by
    simpa only [pow_two] using hX.integrable_mul hX
  rw [integral_sub hi hCH] at he
  rw [norm_sq_L2_eq_integral, integral_congr_ae (hX.coeFn_toLp.mono fun _ h =>
    congrArg (fun x : ℝ => x ^ 2) h)]
  exact sub_eq_zero.mp he.symm

end SBM
