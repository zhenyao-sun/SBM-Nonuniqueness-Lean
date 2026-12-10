import SBM.AffineLikelihoodHorizon
import SBM.ShiftedRectangleLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 650000 in
/-- A bounded strictly positive stopped affine Walsh likelihood
produces a white noise on the same completed filtration. Its rectangle
values are the original Walsh values minus the predictable drift. -/
theorem WhiteNoise.exists_affineLikelihood_whiteNoise
    (W : WhiteNoise F) (k : PredictableL2 F) (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hkT : ∀ z, T < z.2.1 → k.val z = 0)
    {L : Ω → ℝ} (hL : Measurable L) (hLi : Integrable L P)
    (hL₀ : ∀ ω, 0 ≤ L ω) (hmean : (∫ ω, L ω ∂P) = 1)
    {M : ℝ} (hM : 0 < M) (hLb : ∀ᵐ ω ∂P, 1 / 2 ≤ L ω ∧ L ω ≤ M)
    (hLpos : ∀ᵐ ω ∂P, 0 < L ω)
    (hLt : (fun ω => 1 + a * W.walshProcess k T ω) =ᵐ[P] L)
    (hD : ∀ t ∈ Icc (0 : ℝ) T,
      (fun ω => 1 + a * W.walshProcess k t ω) =ᵐ[P] P[L | F.filtration t])
    {b : ℝ → ℝ} (hb : MemLp b 2 volume)
    (hbound : ∀ ω, ∀ r ∈ Ioc (0 : ℝ) T, ∀ y, |k.val (ω, r, y)| ≤ |b y|) :
    ∃ Z : ℝ → Ω → ℝ, ∃ k' : PredictableL2 F,
      (∀ t, Z t =ᵐ[P] W.walshProcess k t) ∧
      k'.val = (fun z => if z.2.1 ∈ Ioc 0 T then
        (a / max (1 / 2) (1 + a * Z z.2.1 z.1)) * k.val z else 0) ∧
      ∃ W' : WhiteNoise (F.ofLikelihood hL hLpos), ∀ r,
        W'.value r =ᵐ[P] W.shiftedWalshValue k' r.predictableIndicator := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  obtain ⟨Z, g, hZe, hg, _⟩ :=
    W.exists_affineLikelihood_walshDrift_all k a T hL hLi hL₀ hmean hM hLb hD
  let H (r : Rectangle) : 0 ≤ r.stop := r.nonneg_start.trans r.start_le_stop
  let V (r : Rectangle) : Ω → ℝ := W.shiftedRectangleValue g (H r) r
  have hV (r : Rectangle) : V r =ᵐ[P] W.shiftedWalshValue g r.predictableIndicator :=
    W.shiftedRectangleValue_ae_eq g (H r) le_rfl
  have hU (U : ℝ) (hTU : T ≤ U) :
      ∃ q : PredictableL2 F, W.HasShiftedSpatialLaw q Q (hT.trans hTU) ∧
        ∀ r : Rectangle, r.stop ≤ U →
          V r =ᵐ[Q] W.shiftedRectangleValue q (hT.trans hTU) r := by
    have hDe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) U) :
        (fun ω => 1 + a * W.walshProcess k t ω) =ᵐ[P] P[L | F.filtration t] :=
      W.affineLikelihood_condExp_extended k hkT a hLi hLt hD ht.1
    have hbe (ω : Ω) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) U) (y : ℝ) :
        |k.val (ω, t, y)| ≤ |b y| := by
      by_cases htT : t ≤ T
      · exact hbound ω t ⟨ht.1, htT⟩ y
      · simp [hkT (ω, t, y) (lt_of_not_ge htT)]
    obtain ⟨Y, q, hYe, hq, hG⟩ := W.exists_affineLikelihood_correctedSpatial_law_indep
      k a (hT.trans hTU) hL hLi hL₀ hmean hM hLb hDe hb hbe
    have hgq := affineLikelihood_drift_congr_horizon W k hTU hkT hZe hYe hg hq
    refine ⟨q, hG, ?_⟩
    intro r hr
    exact ((hV r).trans ((W.shiftedWalshValue_congr_drift hgq r.predictableIndicator).trans
      (W.shiftedRectangleValue_ae_eq q (hT.trans hTU) hr).symm)).filter_mono hQP.ae_le
  have hstop (n : ℕ) (R : Fin n → Rectangle) (j : Fin n) :
      (R j).stop ≤ ∑ i, (R i).stop :=
    Finset.single_le_sum (fun i _ => H (R i)) (Finset.mem_univ j)
  let W' : WhiteNoise (F.ofLikelihood hL hLpos) := by
    refine ⟨V, (fun r => W.shiftedRectangleValue_measurable g (H r) r), ?_, ?_⟩
    · intro n R a
      let U := max T (∑ i, (R i).stop)
      have hTU : T ≤ U := le_max_left _ _
      have hRU (i : Fin n) : (R i).stop ≤ U := (hstop n R i).trans (le_max_right _ _)
      obtain ⟨q, hG, hq⟩ := hU U hTU
      have hQ := W.shiftedRectangle_linear_law_indep q hQP (hT.trans hTU) hG le_rfl (hT.trans hTU)
        R (fun i => (R i).nonneg_start) hRU a
      have hv : (fun ω => ∑ i, a i * V (R i) ω) =ᵐ[Q]
          fun ω => ∑ i, a i * W.shiftedRectangleValue q (hT.trans hTU) (R i) ω := by
        filter_upwards [ae_all_iff.mpr (fun i => hq (R i) (hRU i))] with ω hω
        simp_rw [hω]
      exact (hQ.1.congr hv).map_eq
    · intro t ht n R hs
      let U := max T (max t (∑ i, (R i).stop))
      have hTU : T ≤ U := le_max_left _ _
      have htU : t ≤ U := (le_max_left _ _).trans (le_max_right _ _)
      have hRU (i : Fin n) : (R i).stop ≤ U :=
        (hstop n R i).trans ((le_max_right _ _).trans (le_max_right _ _))
      obtain ⟨q, hG, hq⟩ := hU U hTU
      have hQ := W.shiftedRectangle_independentFuture q hQP (hT.trans hTU) hG ht htU R hs hRU
      have hv : (fun ω i => V (R i) ω) =ᵐ[Q]
          fun ω i => W.shiftedRectangleValue q (hT.trans hTU) (R i) ω := by
        filter_upwards [ae_all_iff.mpr (fun i => hq (R i) (hRU i))] with ω hω
        exact funext hω
      exact (indep_comap_congr_ae hQ.symm hv).symm
  exact ⟨Z, g, hZe, hg, W', hV⟩

end SBM
