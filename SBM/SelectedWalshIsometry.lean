import SBM.SelectedBackwardGapMean
import SBM.ConditionalHeatInitialEvent
import SBM.WalshSquareIncrementConditional

open Filter MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- An earlier selection event preserves the exact Walsh isometry
for the subsequent time increment. -/
theorem WhiteNoise.selected_walsh_increment_isometry (W : WhiteNoise F)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    (g : PredictableL2 F) :
    (∫ ω, (W.walshProcess g t ω - W.walshProcess g a ω) ^ 2 ∂P[|E]) =
      ∫ ω, g.crossEnergy g t ω - g.crossEnergy g a ω ∂P[|E] := by
  let N (ω : Ω) := (W.walshProcess g t ω - W.walshProcess g a ω) ^ 2
  let V (ω : Ω) := g.crossEnergy g t ω - g.crossEnergy g a ω
  have hN : Integrable N P :=
    ((W.memLp_walshProcess g t).sub (W.memLp_walshProcess g a)).integrable_sq
  have hV : Integrable V P := (g.integrable_crossEnergy g t).sub (g.integrable_crossEnergy g a)
  have hCE : P[N - V | F.filtration a] =ᵐ[P] 0 :=
    W.condExp_walsh_square_increment g ha hat
  have hQ := condExp_cond_event_of_condExp (F.filtration.le a) hE hEP
    (hN.sub hV) (integrable_zero Ω ℝ P) stronglyMeasurable_zero hCE
  have hNQ := integrable_cond_initial_event hEP hN
  have hVQ := integrable_cond_initial_event hEP hV
  have heq : (∫ ω, (N - V) ω ∂P[|E]) = 0 := by
    rw [← integral_condExp (F.filtration.le a)]
    exact (integral_congr_ae hQ).trans (integral_zero _ _)
  change (∫ ω, N ω - V ω ∂P[|E]) = 0 at heq
  rw [integral_sub hNQ hVQ] at heq
  exact sub_eq_zero.mp heq

/-- The selected Walsh isometry written as the expected spatial
bracket rate on the exact positive-time cell. -/
theorem WhiteNoise.selected_walsh_increment_isometry_rate (W : WhiteNoise F)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    (g : PredictableL2 F) :
    (∫ ω, (W.walshProcess g t ω - W.walshProcess g a ω) ^ 2 ∂P[|E]) =
      ∫ r in Ioc a t, (∫ ω, g.crossRate g ω r ∂P[|E]) := by
  let Q := P[|E]
  let ν := volume.restrict (Ioc a t)
  have hQ : Q ≪ P := cond_absolutelyContinuous
  have hRate := integrable_cond_initial_event_prod ν hEP
    (g.integrable_crossRate g (s := a) (t := t) ha)
  have hEnergy : (fun ω => g.crossEnergy g t ω - g.crossEnergy g a ω) =ᵐ[Q]
      fun ω => ∫ r in a..t, g.crossRate g ω r := by
    filter_upwards [hQ.ae_le (g.crossEnergy_ae_eq_integral_crossRate g (ha.trans hat)),
      hQ.ae_le (g.crossEnergy_ae_eq_integral_crossRate g ha),
      hQ.ae_le (g.integrable_crossRate g (s := 0) (t := t) le_rfl).prod_right_ae] with ω ht ha' hI
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hat)).2 hI
    have h₁ := hi.mono_set (show uIcc (0 : ℝ) a ⊆ uIcc 0 t by
      rw [uIcc_of_le ha, uIcc_of_le (ha.trans hat)]
      exact Icc_subset_Icc_right hat)
    have h₂ := hi.mono_set (show uIcc a t ⊆ uIcc 0 t by
      rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]
      exact Icc_subset_Icc_left ha)
    rw [ht, ha']
    have he := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
    change (∫ r in 0..a, g.crossRate g ω r) + (∫ r in a..t, g.crossRate g ω r) =
      ∫ r in 0..t, g.crossRate g ω r at he
    exact sub_eq_of_eq_add' he.symm
  rw [W.selected_walsh_increment_isometry ha hat hE hEP g, integral_congr_ae hEnergy]
  simp only [intervalIntegral.integral_of_le hat]
  calc
    _ = ∫ r in Ioc a t, (∫ ω, g.crossRate g ω r ∂Q) :=
      (integral_prod _ hRate).symm.trans (integral_prod_symm _ hRate)

/-- With the same selected law, a bound on the expected spatial
bracket rate gives a variance bound on the original noise. -/
theorem WhiteNoise.selected_walsh_increment_secondMoment_le (W : WhiteNoise F)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    (g : PredictableL2 F) {B : ℝ}
    (hR : ∀ᵐ r ∂volume.restrict (Ioc a t),
      (∫ ω, g.crossRate g ω r ∂P[|E]) ≤ B) :
    (∫ ω, (W.walshProcess g t ω - W.walshProcess g a ω) ^ 2 ∂P[|E]) ≤
      (t - a) * B := by
  let ν := volume.restrict (Ioc a t)
  have hRate := integrable_cond_initial_event_prod ν hEP
    (g.integrable_crossRate g (s := a) (t := t) ha)
  rw [W.selected_walsh_increment_isometry_rate ha hat hE hEP g]
  calc
    _ ≤ ∫ _r in Ioc a t, B :=
      integral_mono_ae hRate.swap.integral_prod_left (integrable_const _) hR
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hat, smul_eq_mul]

end SBM
