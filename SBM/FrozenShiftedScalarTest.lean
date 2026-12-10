import SBM.BackwardShiftedMartingales
import SBM.SelectionLatticeScalarVersions

open MeasureTheory Set Filter

namespace SBM

open SBM.SelectionBackwardLocalization SBM.SelectionLatticeCoordinate

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The original filtration on a closed slab, reindexed from its left
endpoint and held fixed before and after the slab. -/
def frozenSlabTime (a T s : ℝ) : ℝ := a + min T (max 0 s)

theorem monotone_frozenSlabTime (a T : ℝ) : Monotone (frozenSlabTime a T) :=
  fun _ _ h => add_le_add_left (min_le_min_left _ (max_le_max_left _ h)) _

/-- A frozen scalar pairing given at deterministic times has continuous
adapted versions on the shifted slab, with its exact drift and bracket.
The initial random variable is preserved, and the noise and bracket
increments vanish at the new time zero. -/
theorem WhiteNoise.exists_frozen_shifted_scalar_test (W : WhiteNoise F)
    {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (g : PredictableL2 F) (X b v : ℝ → Ω → ℝ)
    (hX : ∀ t ∈ Icc 0 T, Measurable[F.filtration (a + t)] (X t))
    (hb : Integrable (fun z : Ω × ℝ => b z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hv : Integrable (fun z : Ω × ℝ => v z.2 z.1) (P.prod (volume.restrict (Ioc 0 T))))
    (hEq : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P,
      X t ω = X 0 ω + (W.walshProcess g (a + t) ω - W.walshProcess g a ω) +
        ∫ s in Ioc 0 t, b s ω)
    (hBracket : ∀ t ∈ Icc 0 T,
      (fun ω => g.crossEnergy g (a + t) ω - g.crossEnergy g a ω) =ᵐ[P]
        fun ω => ∫ s in Ioc 0 t, v s ω) :
    let F' := reindexFiltration F.filtration (frozenSlabTime a T) (monotone_frozenSlabTime a T)
    ∃ Y M A : ℝ → Ω → ℝ,
      Adapted F' Y ∧ Martingale M F' P ∧
      Martingale (fun t ω => M t ω ^ 2 - A t ω) F' P ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧ (∀ ω, Continuous (fun t => M t ω)) ∧
      (∀ ω, Continuous (fun t => A t ω)) ∧
      (∀ ω, Y 0 ω = X 0 ω ∧ M 0 ω = 0 ∧ A 0 ω = 0) ∧
      (∀ t ∈ Icc 0 T, Y t =ᵐ[P] X t) ∧
      (∀ t, M t =ᵐ[P] fun ω => W.walshProcess g (frozenSlabTime a T t) ω - W.walshProcess g a ω) ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T,
        Y t ω = Y 0 ω + M t ω + (∫ s in Ioc 0 t, b s ω) ∧ A t ω = ∫ s in Ioc 0 t, v s ω := by
  classical
  intro F'
  obtain ⟨N, C, hN, hC, hNc, hCc, _, hNe, hCe⟩ := exists_continuous_walsh_and_square W g
  let r (t : ℝ) := min T (max 0 t)
  let σ := frozenSlabTime a T
  have hr (t : ℝ) : r t ∈ Icc 0 T := ⟨le_min hT (le_max_left _ _), min_le_left _ _⟩
  have hrid (t : ℝ) (ht : t ∈ Icc 0 T) : r t = t := by simp [r, max_eq_right ht.1, min_eq_right ht.2]
  have hσeq (t : ℝ) : σ t = a + r t := rfl
  have hσafter (t : ℝ) : a ≤ σ t := le_add_of_nonneg_right (hr t).1
  have hr0 : r 0 = 0 := hrid 0 ⟨le_rfl, hT⟩
  have hσ0 : σ 0 = a := by rw [hσeq, hr0, add_zero]
  have hrc : Continuous r := continuous_const.min (continuous_const.max continuous_id)
  have hσc : Continuous σ := continuous_const.add hrc
  let M (t : ℝ) (ω : Ω) := N (σ t) ω - N a ω
  let A (t : ℝ) (ω : Ω) := C (σ t) ω - C a ω
  have hMm := martingale_increment_reindex (s := a) hN (monotone_frozenSlabTime a T) hσafter
  have hLp (t : ℝ) : MemLp (N t) 2 P :=
    (memLp_congr_ae ((hNe t).trans (W.walshProcess_ae_eq g t))).2 (Lp.memLp _)
  have hMAm : Martingale (fun t ω => M t ω ^ 2 - A t ω) F' P := by
    have hCross : Martingale (fun t ω => N t ω * N t ω - C t ω) F.filtration P := by
      simpa only [← pow_two] using hC
    simpa only [M, A, ← pow_two] using
      martingale_increment_cross_reindex (s := a) hN hN hLp hLp hCross
        (monotone_frozenSlabTime a T) hσafter
  have hMc (ω : Ω) : Continuous (fun t => M t ω) := ((hNc ω).comp hσc).sub continuous_const
  have hAc (ω : Ω) : Continuous (fun t => A t ω) := ((hCc ω).comp hσc).sub continuous_const
  let G := {ω | IntegrableOn (fun s => b s ω) (Ioc 0 T)}
  have hG : ∀ᵐ ω ∂P, ω ∈ G := hb.prod_right_ae
  let Y (t : ℝ) (ω : Ω) := if ω ∈ G then X 0 ω + M t ω + ∫ s in Ioc 0 (r t), b s ω else X 0 ω
  have hYe (t : ℝ) : Y t =ᵐ[P] X (r t) := by
    filter_upwards [hG, hEq (r t) (hr t), hNe (σ t), hNe a] with ω hω he hn hna
    have hStep : N (σ t) ω - N a ω =
        W.walshProcess g (a + r t) ω - W.walshProcess g a ω := by rw [hn, hna, hσeq]
    rw [show Y t ω = _ from if_pos hω, he]
    change X 0 ω + (N (σ t) ω - N a ω) + _ = _
    rw [hStep]
  have hYa : Adapted F' Y := by
    intro t
    exact (F.measurable_of_ae_eq (ha.trans (hσafter t)) (hX (r t) (hr t)) (hYe t).symm).stronglyMeasurable
  have hYc (ω : Ω) : Continuous (fun t => Y t ω) := by
    by_cases hg : ω ∈ G
    · have hc : ContinuousOn (fun t => ∫ s in Ioc 0 t, b s ω) (Icc 0 T) := by
        have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hg
        have h := intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc (a := 0) (b := T))
        rw [uIcc_of_le hT] at h
        exact h.congr fun t ht => intervalIntegral.integral_of_le ht.1 |>.symm
      simpa only [Y, if_pos hg] using (continuous_const.add (hMc ω)).add (hc.comp_continuous hrc hr)
    · simp only [Y, if_neg hg, continuous_const]
  have hZeros (ω : Ω) : Y 0 ω = X 0 ω ∧ M 0 ω = 0 ∧ A 0 ω = 0 := by
    by_cases hg : ω ∈ G <;> simp [Y, M, A, hg, hr0, hσ0]
  have hAeq (t : ℝ) (ht : t ∈ Icc 0 T) : A t =ᵐ[P] fun ω => ∫ s in Ioc 0 t, v s ω := by
    filter_upwards [hCe (σ t), hCe a, hBracket t ht] with ω hc hca he
    change C (σ t) ω - C a ω = _
    rw [hc, hca, hσeq, hrid t ht, he]
  have hAP := ae_all_Icc_eq_of_continuous A (fun t ω => ∫ s in Ioc 0 t, v s ω)
    (ae_of_all _ fun ω => (hAc ω).continuousOn)
    (ae_continuousOn_timePrimitive hT v hv) hAeq
  refine ⟨Y, M, A, hYa, hMm, hMAm, hYc, hMc, hAc, hZeros,
    (fun t ht => by simpa only [hrid t ht] using hYe t), ?_, ?_⟩
  · intro t
    filter_upwards [hNe (σ t), hNe a] with ω ht ha'
    simp only [M, ht, ha']
    rfl
  · filter_upwards [hG, hAP] with ω hω hωA
    intro t ht
    refine ⟨?_, hωA t ht⟩
    rw [(hZeros ω).1, show Y t ω = _ from if_pos hω, hrid t ht]

end SBM
