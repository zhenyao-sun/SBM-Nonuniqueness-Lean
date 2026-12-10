import SBM.FrozenShiftedCrossTest

open MeasureTheory Set Filter

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Shifted continuous versions for a drifted and a drift-free Walsh
test, with both squares and the cross compensator on the same basis. -/
theorem WhiteNoise.exists_frozen_shifted_paired_tests (W : WhiteNoise F)
    {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (g k : PredictableL2 F)
    (X Y b : ℝ → Ω → ℝ)
    (hX : ∀ t ∈ Icc 0 T, Measurable[F.filtration (a + t)] (X t))
    (hY : ∀ t ∈ Icc 0 T, Measurable[F.filtration (a + t)] (Y t))
    (hb : Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hXeq : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
      X t ω = X 0 ω + (W.walshProcess g (a + t) ω - W.walshProcess g a ω) +
        ∫ s in Ioc 0 t, b s ω)
    (hYeq : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
      Y t ω = Y 0 ω + (W.walshProcess k (a + t) ω - W.walshProcess k a ω)) :
    let F' := reindexFiltration F.filtration (frozenSlabTime a T) (monotone_frozenSlabTime a T)
    ∃ X' Y' M N A B C : ℝ → Ω → ℝ,
      Adapted F' X' ∧ Adapted F' Y' ∧
      Martingale M F' P ∧ Martingale N F' P ∧
      Martingale (fun t ω => M t ω ^ 2 - A t ω) F' P ∧
      Martingale (fun t ω => N t ω ^ 2 - B t ω) F' P ∧
      Martingale (fun t ω => M t ω * N t ω - C t ω) F' P ∧
      (∀ ω, Continuous (fun t => X' t ω)) ∧ (∀ ω, Continuous (fun t => Y' t ω)) ∧
      (∀ ω, Continuous (fun t => M t ω)) ∧ (∀ ω, Continuous (fun t => N t ω)) ∧
      (∀ ω, Continuous (fun t => A t ω)) ∧ (∀ ω, Continuous (fun t => B t ω)) ∧
      (∀ ω, Continuous (fun t => C t ω)) ∧
      (∀ ω, M 0 ω = 0 ∧ N 0 ω = 0) ∧
      (∀ t ∈ Icc 0 T, X' t =ᵐ[P] X t) ∧ (∀ t ∈ Icc 0 T, Y' t =ᵐ[P] Y t) ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
        X' t ω = X' 0 ω + M t ω + (∫ r in Ioc 0 t, b r ω) ∧ Y' t ω = Y' 0 ω + N t ω ∧
        A t ω = (∫ r in Ioc 0 t, g.crossRate g ω (a + r)) ∧
        B t ω = (∫ r in Ioc 0 t, k.crossRate k ω (a + r)) ∧
        C t ω = ∫ r in Ioc 0 t, g.crossRate k ω (a + r) := by
  intro F'
  let α (t : ℝ) (ω : Ω) := g.crossRate g ω (a + t)
  let β (t : ℝ) (ω : Ω) := k.crossRate k ω (a + t)
  have hZero : Integrable (fun _ : Ω × ℝ => (0 : ℝ)) (P.prod (volume.restrict (Ioc 0 T))) :=
    integrable_zero _ _ _
  have hYeq' (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ ω ∂P,
      Y t ω = Y 0 ω + (W.walshProcess k (a + t) ω - W.walshProcess k a ω) +
        ∫ r in Ioc 0 t, (0 : ℝ) := by simpa only [integral_zero, add_zero] using hYeq t ht
  obtain ⟨X', M, A, hXa, hM, hA, hXc, hMc, hAc, hM₀, hXe, hMe, hXp⟩ :=
    W.exists_frozen_shifted_scalar_test ha hT g X b α hX hb (g.integrable_frozen_shift_crossRate g ha)
      hXeq (fun _ ht => g.frozen_shift_crossEnergy g ha ht.1)
  obtain ⟨Y', N, B, hYa, hN, hB, hYc, hNc, hBc, hN₀, hYe, hNe, hYp⟩ :=
    W.exists_frozen_shifted_scalar_test ha hT k Y (fun _ _ => 0) β hY hZero
      (k.integrable_frozen_shift_crossRate k ha) hYeq' (fun _ ht => k.frozen_shift_crossEnergy k ha ht.1)
  obtain ⟨C, hC, hCc, hCp⟩ :=
    W.exists_frozen_shifted_cross_test ha hT g k M N hM.adapted hN.adapted hMe hNe
  refine ⟨X', Y', M, N, A, B, C, hXa, hYa, hM, hN, hA, hB, hC, hXc, hYc, hMc,
    hNc, hAc, hBc, hCc, fun ω => ⟨(hM₀ ω).2.1, (hN₀ ω).2.1⟩, hXe, hYe, ?_⟩
  filter_upwards [hXp, hYp, hCp] with ω hωX hωY hωC
  intro t ht
  exact ⟨(hωX t ht).1, by simpa only [integral_zero, add_zero] using (hωY t ht).1,
    (hωX t ht).2, (hωY t ht).2, hωC t ht⟩

end SBM
