import SBM.RegularizedReplayInitialVersion
import SBM.RegularizedReplayComparison
import SBM.WalshConditionalFuture
import SBM.SelectionSignLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open SBM.SelectionSignLaw SBM.SelectionSignProjection

namespace SBM

open private walshIntegral_eq_zero_of_val_eq_zero from SBM.WalshConditionalFuture

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The identically zero profile solves the unforced regularized equation. -/
theorem PrescribedRegularizedMildOn.zero (W : WhiteNoise F) (η T : ℝ) :
    PrescribedRegularizedMildOn W η T (fun _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  refine ⟨measurable_const, fun _ => EventuallyEq.rfl, ⟨0, le_rfl, fun _ _ _ => by simp⟩, ?_⟩
  intro t ht x
  let g : PredictableL2 F := ⟨0, measurable_const, MemLp.zero⟩
  have he : W.walshIntegral.integral g = 0 := walshIntegral_eq_zero_of_val_eq_zero W g rfl
  refine ⟨g, ?_, ?_⟩
  · funext p
    simp [g, regularizedConvolutionIntegrand, regularizedCoeff]
  · filter_upwards [Lp.coeFn_zero (μ := P) (p := 2) (E := ℝ)] with ω hω
    simp [he, heatFlow, driftConvolution]

/-- The actual unforced regularized reference with nonnegative bounded
Lipschitz initial data is nonnegative at every fixed observation. -/
theorem RegularizedReplayState.ae_nonnegative_of_unforced
    {η : ℝ} (hη : 0 < η) {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (hf₀ : ∀ x, 0 ≤ f x)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf.continuous.measurable hBf))
    (hU : U.control = fun _ _ _ => 0) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∀ᵐ ω ∂P, 0 ≤ U.field ω t x := by
  obtain ⟨V, hVc, hV₀, hV⟩ := U.exists_initial_version
  have hInit (y : ℝ) : ∀ᵐ ω ∂P, V.field ω 0 y = f y :=
    ae_of_all _ fun ω => by simpa [BoundedPredictableField.freeHeat, heatFlow] using hV₀ ω 0 y le_rfl
  have hM := V.prescribedMildOn (T := t) hf.continuous.measurable hBf hInit
  have hB : regularizedDriftSource η V.control V.field = fun _ _ _ => 0 := by
    rw [hVc, hU]
    funext ω r y
    simp [regularizedDriftSource]
  rw [hB] at hM
  have hOrder := hM.compare_bounded_sources hη ht hf (show LipschitzWith 0 (fun _ : ℝ => (0 : ℝ)) from LipschitzWith.of_dist_le_mul fun _ _ => by simp) hBf
    (show ∀ _ : ℝ, |(0 : ℝ)| ≤ 0 from fun _ => by simp) hf₀
    (PrescribedRegularizedMildOn.zero W η t) measurable_const measurable_const
    (show 0 ≤ (0 : ℝ) from le_rfl) (show 0 ≤ (0 : ℝ) from le_rfl)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => le_rfl) t ⟨ht.le, le_rfl⟩ x
  exact hOrder.mono fun ω ho => ho.trans_eq (hV ω t x ht)

omit [IsProbabilityMeasure P] in
/-- Each fixed sign in a finite uniform sign array inherits
nonnegativity from the marginal law on the common reference space. -/
theorem ae_nonnegative_of_fairSign_marginal {S : Type} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] {n : ℕ}
    (X : Signs n → S → ℝ) (hX : Measurable (fun p : Signs n × S => X p.1 p.2))
    {Y : Ω → ℝ} (hY : Measurable Y)
    (hLaw : ((fairSigns n).prod ν).map (fun p : Signs n × S => X p.1 p.2) = P.map Y)
    (hY₀ : ∀ᵐ ω ∂P, 0 ≤ Y ω) (e : Signs n) : ∀ᵐ s ∂ν, 0 ≤ X e s := by
  have hμ : ∀ᵐ p ∂(fairSigns n).prod ν, 0 ≤ X p.1 p.2 := by
    apply (ae_map_iff hX.aemeasurable measurableSet_Ici).1
    rw [hLaw]
    exact (ae_map_iff hY.aemeasurable measurableSet_Ici).2 hY₀
  have hS := (Measure.ae_prod_iff_ae_ae (hX measurableSet_Ici)).1 hμ
  rw [fairSigns_eq_count, Measure.ae_smul_measure_eq (by simp)] at hS
  exact Measure.ae_count_iff.mp hS e


/-- The archived tent profile is one-Lipschitz. -/
theorem tent_lipschitzWith : LipschitzWith 1 tent := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, tent]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using abs_abs_sub_abs_le_abs_sub x y

/-- A predictable tent-start reference family with its actual unforced
mild equation satisfies pointwise almost-sure nonnegativity. -/
theorem WhiteNoise.ae_nonnegative_tent_reference (W : WhiteNoise F) {η : ℝ} (hη : 0 < η)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hU : ∀ T : ℝ, ∃ M : ℝ, ∀ z : SpaceTime, z.1 ≤ T →
      Integrable (fun ω => u ω z.1 z.2 ^ 2) P ∧ (∫ ω, u ω z.1 z.2 ^ 2 ∂P) ≤ M)
    (hum : ∀ t > 0, ∀ x, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t x ∧
      ∀ᵐ ω ∂P, u ω t x = heatFlow tent t x + W.walshIntegral.integral g ω)
    {t : ℝ} (ht : 0 < t) (x : ℝ) : ∀ᵐ ω ∂P, 0 ≤ u ω t x := by
  have hBound (x : ℝ) : |tent x| ≤ 1 := (abs_of_nonneg (tent_nonneg x)).trans_le (tent_le_one x)
  let d := BoundedPredictableField.freeHeat (F := F) tent continuous_tent.measurable hBound
  let U : RegularizedReplayState W η d :=
    { control := fun _ _ _ => 0
      field := u
      bound := 0
      bound_nonneg := le_rfl
      control_bound := fun _ _ _ => by simp
      control_predictable := measurable_const
      field_predictable := hu
      moments := fun T => by
        obtain ⟨M, hM⟩ := hU T
        exact ⟨M, (integral_nonneg fun _ => sq_nonneg _).trans (hM (T, 0) le_rfl).2, hM⟩
      mild := fun r hr y => by
        obtain ⟨g, hg, he⟩ := hum r hr y
        refine ⟨g, hg, ?_⟩
        simpa [d, BoundedPredictableField.freeHeat, hr.le, driftConvolution, regularizedDriftSource] using he }
  exact U.ae_nonnegative_of_unforced hη tent_lipschitzWith hBound tent_nonneg rfl ht x

omit [IsProbabilityMeasure P] in
/-- Project the canonical replay's finite-dimensional marginal law at
one site. Every fixed sign replay inherits the nonnegative reference
at that site. -/
theorem ae_nonnegative_of_replay_site_laws {S : Type} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] {n : ℕ}
    (X : Signs n → Field S)
    (hX : ∀ t x, Measurable (fun p : Signs n × S => X p.1 p.2 t x))
    (Y : Field Ω) (hY : ∀ t x, Measurable (fun ω => Y ω t x))
    (hLaw : ∀ (k : ℕ) (site : Fin k → SpaceTime), (∀ i, 0 < (site i).1) →
      ((fairSigns n).prod ν).map (fun p i => X p.1 p.2 (site i).1 (site i).2) =
        P.map (fun ω i => Y ω (site i).1 (site i).2))
    {t : ℝ} (ht : 0 < t) (x : ℝ) (hY₀ : ∀ᵐ ω ∂P, 0 ≤ Y ω t x) (e : Signs n) :
    ∀ᵐ ω ∂ν, 0 ≤ X e ω t x := by
  have he := hLaw 1 (fun _ => (t, x)) (fun _ => ht)
  let eval (v : Fin 1 → ℝ) := v 0
  have hm : Measurable eval := measurable_pi_apply 0
  have hE := congrArg (Measure.map eval) he
  rw [Measure.map_map hm (measurable_pi_lambda _ fun _ => hX t x),
    Measure.map_map hm (measurable_pi_lambda _ fun _ => hY t x)] at hE
  exact ae_nonnegative_of_fairSign_marginal (P := P) (ν := ν) (fun e ω => X e ω t x)
    (hX t x) (hY t x) (by simpa only [eval, Function.comp_apply] using hE) hY₀ e

end SBM
