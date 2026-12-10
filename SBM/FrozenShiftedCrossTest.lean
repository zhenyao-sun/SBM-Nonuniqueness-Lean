import SBM.FrozenWalshCombination

open MeasureTheory Set Filter

namespace SBM

open SBM.SelectionBackwardLocalization SBM.SelectionLatticeCoordinate

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Two continuous shifted Walsh versions have the continuous exact
cross bracket on the same clock. This keeps the original noise in
both scalar tests. -/
theorem WhiteNoise.exists_frozen_shifted_cross_test (W : WhiteNoise F)
    {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) (g h : PredictableL2 F) (M N : ℝ → Ω → ℝ)
    (hMa : Adapted (reindexFiltration F.filtration (frozenSlabTime a T) (monotone_frozenSlabTime a T)) M)
    (hNa : Adapted (reindexFiltration F.filtration (frozenSlabTime a T) (monotone_frozenSlabTime a T)) N)
    (hM : ∀ t, M t =ᵐ[P] fun ω => W.walshProcess g (frozenSlabTime a T t) ω - W.walshProcess g a ω)
    (hN : ∀ t, N t =ᵐ[P] fun ω => W.walshProcess h (frozenSlabTime a T t) ω - W.walshProcess h a ω) :
    let F' := reindexFiltration F.filtration (frozenSlabTime a T) (monotone_frozenSlabTime a T)
    ∃ C : ℝ → Ω → ℝ,
      Martingale (fun t ω => M t ω * N t ω - C t ω) F' P ∧
      (∀ ω, Continuous (fun t => C t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, C t ω = ∫ r in Ioc 0 t, g.crossRate h ω (a + r) := by
  classical
  intro F'
  let σ := frozenSlabTime a T
  have hσaf (t : ℝ) : a ≤ σ t := le_add_of_nonneg_right (le_min hT (le_max_left _ _))
  have hσc : Continuous σ :=
    continuous_const.add (continuous_const.min (continuous_const.max continuous_id))
  let good := {ω | Continuous (fun t => g.crossEnergy h t ω)}
  let C (t : ℝ) (ω : Ω) := if ω ∈ good then g.crossEnergy h (σ t) ω - g.crossEnergy h a ω else 0
  have hCg : ∀ᵐ ω ∂P, ω ∈ good := g.continuous_crossEnergy_ae h
  have hCe (t : ℝ) : C t =ᵐ[P] fun ω => g.crossEnergy h (σ t) ω - g.crossEnergy h a ω :=
    hCg.mono fun ω hw => if_pos hw
  have hCc (ω : Ω) : Continuous (fun t => C t ω) := by
    by_cases hw : ω ∈ good
    · exact (((show Continuous (fun t => g.crossEnergy h t ω) from hw).comp hσc).sub continuous_const).congr
        (fun t => (if_pos hw).symm)
    · simp only [C, if_neg hw]
      exact continuous_const
  have hCa (r : ℝ) : StronglyMeasurable[F' r] (C r) :=
    (F.measurable_of_ae_eq (ha.trans (hσaf r))
      ((g.measurable_crossEnergy h (σ r)).sub
        ((g.measurable_crossEnergy h a).mono (F.filtration.mono (hσaf r)) le_rfl))
      (hCe r).symm).stronglyMeasurable
  have hΓ := martingale_increment_cross_reindex (s := a)
    (W.walshProcess_martingale g) (W.walshProcess_martingale h)
    (W.memLp_walshProcess g) (W.memLp_walshProcess h) (walshCrossCompensated_real_martingale W g h)
    (monotone_frozenSlabTime a T) hσaf
  have hΓ' : Martingale (fun t ω => M t ω * N t ω - C t ω) F' P := by
    have he (t : ℝ) :
        (fun ω => M t ω * N t ω - C t ω) =ᵐ[P] fun ω =>
          (W.walshProcess g (σ t) ω - W.walshProcess g a ω) *
            (W.walshProcess h (σ t) ω - W.walshProcess h a ω) -
               (g.crossEnergy h (σ t) ω - g.crossEnergy h a ω) := by
      filter_upwards [hM t, hN t, hCe t] with ω hm hn hc
      simp only [σ, hm, hn, hc]
    exact ⟨fun t => ((hMa t).mul (hNa t)).sub (hCa t), fun s t hst =>
      (condExp_congr_ae (he t)).trans ((hΓ.condExp_ae_eq hst).trans (he s).symm)⟩
  refine ⟨C, hΓ', hCc, ?_⟩
  have hV := g.integrable_frozen_shift_crossRate (T := T) h ha
  apply ae_all_Icc_eq_of_continuous C (fun t ω => ∫ r in Ioc 0 t, g.crossRate h ω (a + r))
    (ae_of_all _ fun ω => (hCc ω).continuousOn) (ae_continuousOn_timePrimitive hT _ hV)
  intro t ht
  have hs : σ t = a + t := by simp [σ, frozenSlabTime, max_eq_right ht.1, min_eq_right ht.2]
  exact (hCe t).trans (by simpa only [hs] using g.frozen_shift_crossEnergy h ha ht.1)

end SBM
