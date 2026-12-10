import SBM.FrozenInitialConditioning

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A post-start Walsh increment still has zero mean after conditioning
on an initial event and multiplying by a bounded initial weight. -/
theorem WhiteNoise.integral_initial_weight_shifted_walsh
    (W : WhiteNoise F) {a T : ℝ} (hT : 0 ≤ T) (g : PredictableL2 F)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {w : Ω → ℝ} {R : ℝ} (hw : StronglyMeasurable[F.filtration a] w)
    (hwR : ∀ ω, ‖w ω‖ ≤ R) :
    let σ := frozenSlabTime a T
    ∀ t, (∫ ω, w ω * (W.walshProcess g (σ t) ω - W.walshProcess g a ω) ∂P[|E]) = 0 := by
  intro σ t
  let Q := P[|E]
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  let F' := reindexFiltration F.filtration σ (monotone_frozenSlabTime a T)
  have hAfter (r : ℝ) : a ≤ σ r := le_add_of_nonneg_right (le_min hT (le_max_left _ _))
  have hW : Martingale (fun r ω => W.walshProcess g (σ r) ω - W.walshProcess g a ω) F' P :=
    martingale_increment_reindex (s := a) (W.walshProcess_martingale g) (monotone_frozenSlabTime a T) hAfter
  have hM := martingale_mul_initial_weight
    (martingale_cond_initial_event hEP (frozenSlab_initial_event hT hE) hW)
    (fun r => hw.mono (F.filtration.mono (hAfter r))) hwR
  let r := min 0 t
  have hr : r ≤ t := min_le_right _ _
  have hrσ : σ r = a := by
    simp [σ, frozenSlabTime, r, min_eq_right hT]
  rw [← integral_condExp (F'.le r), integral_congr_ae (hM.condExp_ae_eq hr)]
  simp only [hrσ, sub_self, mul_zero, integral_zero]

end SBM
