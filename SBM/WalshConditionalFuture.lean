import SBM.WalshEnergy

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

private theorem walshIntegral_eq_zero_of_val_eq_zero (W : WhiteNoise F)
    (g : PredictableL2 F) (hg : g.val = 0) : W.walshIntegral.integral g = 0 := by
  simpa only [zero_smul, add_zero] using W.walshIntegral.linear 0 0 g g g
    (ae_of_all _ fun z => by rw [hg]; simp)

/-- A predictable integrand supported strictly after the observation
time has conditional Walsh mean zero. -/
theorem WhiteNoise.condExp_futureWalsh_eq_zero (W : WhiteNoise F)
    (g : PredictableL2 F) (s : ℝ) (hsupp : ∀ z, z.2.1 ≤ s → g.val z = 0) :
    P[(W.walshIntegral.integral g : Ω → ℝ) | F.filtration s] =ᵐ[P] 0 := by
  have h : (g.restrictTime s).val = 0 := by
    funext z
    change (timeCut Ω s).indicator g.val z = 0
    by_cases hz : z ∈ timeCut Ω s
    · rw [Set.indicator_of_mem hz, hsupp z hz.2.1.2]
    · exact Set.indicator_of_notMem hz _
  rw [← WhiteNoise.walshProcess]
  exact (W.walshProcess_ae_eq g s).trans (by
    rw [walshIntegral_eq_zero_of_val_eq_zero W _ h]
    exact Lp.coeFn_zero ℝ 2 P)

/-- The conditional heat-flow mean for a restarted one-time mild
identity follows once its Walsh integrand has strictly future support. -/
theorem WhiteNoise.condExp_add_futureWalsh_eq (W : WhiteNoise F)
    (g : PredictableL2 F) (s : ℝ) (hsupp : ∀ z, z.2.1 ≤ s → g.val z = 0)
    {X D : Ω → ℝ} (hD : StronglyMeasurable[F.filtration s] D) (hDi : Integrable D P)
    (heq : X =ᵐ[P] fun ω => D ω + W.walshIntegral.integral g ω) :
    P[X | F.filtration s] =ᵐ[P] D := by
  let Z : Ω → ℝ := W.walshIntegral.integral g
  have hi : Integrable Z P := (Lp.memLp (W.walshIntegral.integral g)).integrable (by norm_num)
  refine (condExp_congr_ae heq).trans ((condExp_add hDi hi _).trans ?_)
  filter_upwards [W.condExp_futureWalsh_eq_zero g s hsupp] with ω hω
  rw [Pi.add_apply, condExp_of_stronglyMeasurable (F.filtration.le s) hD hDi]
  change D ω + P[(W.walshIntegral.integral g : Ω → ℝ) | F.filtration s] ω = D ω
  rw [hω, Pi.zero_apply, add_zero]

end SBM
