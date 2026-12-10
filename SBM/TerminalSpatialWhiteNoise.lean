import SBM.ShiftedSpatialAfterTerminal
import SBM.ChronologicalShiftedSpatialLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 950000 in
/-- Scalar shifted Gaussian increment laws up to the terminal
likelihood determine the full adapted white noise. -/
theorem WhiteNoise.exists_whiteNoise_of_terminalSpatialLaw (W : WhiteNoise F)
    (k : PredictableL2 F) {T : ℝ} (hT : 0 ≤ T)
    (hzero : ∀ z, T < z.2.1 → k.val z = 0)
    {L : Ω → ℝ} (hL : Measurable[F.filtration T] L) (hLi : Integrable L P)
    (hL₀ : ∀ ω, 0 ≤ L ω) (hmean : ∫ ω, L ω ∂P = 1)
    (hLpos : ∀ᵐ ω ∂P, 0 < L ω)
    (hG : W.HasShiftedSpatialLaw k (likelihoodMeasure P L) hT) :
    ∃ W' : WhiteNoise (F.ofLikelihood (hL.mono (F.filtration.le _) le_rfl) hLpos),
      ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator := by
  let Q := likelihoodMeasure P L
  letI : IsProbabilityMeasure Q := likelihoodMeasure_isProbability hLi (ae_of_all _ hL₀) hmean
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  let H (r : Rectangle) : 0 ≤ r.stop := r.nonneg_start.trans r.start_le_stop
  let V (r : Rectangle) : Ω → ℝ := W.shiftedRectangleValue k (H r) r
  have hV (r : Rectangle) : V r =ᵐ[P] W.shiftedWalshValue k r.predictableIndicator :=
    W.shiftedRectangleValue_ae_eq k (H r) le_rfl
  have hU (U : ℝ) (hTU : T ≤ U) :
      W.HasShiftedSpatialLaw k Q (hT.trans hTU) ∧
        ∀ r : Rectangle, r.stop ≤ U →
          V r =ᵐ[Q] W.shiftedRectangleValue k (hT.trans hTU) r := by
    refine ⟨W.hasShiftedSpatialLaw_after_terminal k hT hTU hzero hL hLi hL₀ hmean hG, ?_⟩
    intro r hr
    exact ((hV r).trans (W.shiftedRectangleValue_ae_eq k (hT.trans hTU) hr).symm).filter_mono hQP.ae_le
  have hstop (n : ℕ) (R : Fin n → Rectangle) (j : Fin n) :
      (R j).stop ≤ ∑ i, (R i).stop :=
    Finset.single_le_sum (fun i _ => H (R i)) (Finset.mem_univ j)
  let W' : WhiteNoise (F.ofLikelihood (hL.mono (F.filtration.le _) le_rfl) hLpos) := by
    refine ⟨V, (fun r => W.shiftedRectangleValue_measurable k (H r) r), ?_, ?_⟩
    · intro n R a
      let U := max T (∑ i, (R i).stop)
      have hTU : T ≤ U := le_max_left _ _
      have hRU (i : Fin n) : (R i).stop ≤ U := (hstop n R i).trans (le_max_right _ _)
      obtain ⟨hGU, hq⟩ := hU U hTU
      have hQ := W.shiftedRectangle_linear_law_indep k hQP (hT.trans hTU) hGU le_rfl (hT.trans hTU)
        R (fun i => (R i).nonneg_start) hRU a
      have hv : (fun ω => ∑ i, a i * V (R i) ω) =ᵐ[Q]
          fun ω => ∑ i, a i * W.shiftedRectangleValue k (hT.trans hTU) (R i) ω := by
        filter_upwards [ae_all_iff.mpr (fun i => hq (R i) (hRU i))] with ω hω
        simp_rw [hω]
      exact (hQ.1.congr hv).map_eq
    · intro t ht n R hs
      let U := max T (max t (∑ i, (R i).stop))
      have hTU : T ≤ U := le_max_left _ _
      have htU : t ≤ U := (le_max_left _ _).trans (le_max_right _ _)
      have hRU (i : Fin n) : (R i).stop ≤ U :=
        (hstop n R i).trans ((le_max_right _ _).trans (le_max_right _ _))
      obtain ⟨hGU, hq⟩ := hU U hTU
      have hQ := W.shiftedRectangle_independentFuture k hQP (hT.trans hTU) hGU ht htU R hs hRU
      have hv : (fun ω i => V (R i) ω) =ᵐ[Q]
          fun ω i => W.shiftedRectangleValue k (hT.trans hTU) (R i) ω := by
        filter_upwards [ae_all_iff.mpr (fun i => hq (R i) (hRU i))] with ω hω
        exact funext hω
      exact (indep_comap_congr_ae hQ.symm hv).symm
  exact ⟨W', hV⟩

set_option maxHeartbeats 850000 in
/-- With any fixed sign sequence and its disjoint stopped source laws,
the product likelihood gives white noise on the entire time axis after
subtracting the sum of the local stochastic logarithms. -/
theorem WhiteNoise.exists_chronological_shiftedWhiteNoise (W : WhiteNoise F)
    (clock : ℕ → ℝ) (hc : Monotone clock) (hc₀ : clock 0 = 0)
    (D : ℕ → Ω → ℝ) (hD : ∀ i, Measurable[F.filtration (clock (i + 1))] (D i))
    (hbound : ∀ i, ∀ᵐ ω ∂P, D i ω ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hmean : ∀ i, P[D i | F.filtration (clock i)] =ᵐ[P] 1)
    (k : ℕ → PredictableL2 F) (n : ℕ)
    (hsupp : ∀ i < n, ∀ z, z.2.1 ∉ Ioc (clock i) (clock (i + 1)) → (k i).val z = 0)
    (hlocal : ∀ i < n, ∃ C ≥ 0, (∀ᵐ ω ∂P, (∫ p, (k i).val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2) ∧
      ∃ W' : WhiteNoise (F.ofLikelihood ((hD i).mono (F.filtration.le _) le_rfl)
        ((hbound i).mono fun _ h => (by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1)),
        ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue (k i) r.predictableIndicator) :
    ∃ (hL : Measurable (chronologicalDensity D n))
      (hLpos : ∀ᵐ ω ∂P, 0 < chronologicalDensity D n ω),
      ∃ W' : WhiteNoise (F.ofLikelihood hL hLpos), ∀ r,
        W'.value r =ᵐ[P] W.shiftedWalshValue
          (PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) k) r.predictableIndicator := by
  let L := chronologicalDensity D n
  let K := PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) k
  have hL : Measurable[F.filtration (clock n)] L := by
    unfold L chronologicalDensity
    exact Finset.measurable_prod _ fun i hi =>
      (hD i).mono (F.filtration.mono (hc (Finset.mem_range.mp hi))) le_rfl
  have hLm : Measurable L := hL.mono (F.filtration.le _) le_rfl
  have hLi : Integrable L P := chronologicalDensity_integrable D
    (fun i => (hD i).mono (F.filtration.le _) le_rfl) hbound n
  have hLp : ∀ᵐ ω ∂P, 0 < L ω := (chronologicalDensity_mem_Icc D hbound n).mono fun _ h =>
    (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n).trans_le h.1
  have hmeanL : (∫ ω, L ω ∂P) = 1 :=
    chronologicalDensity_integral_eq_one F.filtration clock hc D hD hbound hmean n
  let L₀ (ω : Ω) := max 0 (L ω)
  have hL₀ : L₀ =ᵐ[P] L := hLp.mono fun _ h => max_eq_right h.le
  have hL₀m : Measurable[F.filtration (clock n)] L₀ := measurable_const.max hL
  have hL₀p : ∀ᵐ ω ∂P, 0 < L₀ ω := by
    filter_upwards [hL₀, hLp] with ω he hp
    exact he ▸ hp
  have hQ : likelihoodMeasure P L₀ = likelihoodMeasure P L :=
    withDensity_congr_ae (hL₀.mono fun _ h => congrArg ENNReal.ofReal h)
  have hcut (z : Ω × SpaceTime) (hz : clock n < z.2.1) : K.val z = 0 := by
    change (∑ i ∈ Finset.range n, (1 : ℝ) * (k i).val z) = 0
    apply Finset.sum_eq_zero
    intro i hi
    have hin := Finset.mem_range.mp hi
    rw [hsupp i hin z (fun h => hz.not_ge (h.2.trans (hc hin))), mul_zero]
  have hG : W.HasShiftedSpatialLaw K (likelihoodMeasure P L) (hc₀ ▸ hc (Nat.zero_le n)) :=
    W.hasShiftedSpatialLaw_chronological clock hc hc₀ D hD hbound hmean k n hsupp hlocal
  rw [← hQ] at hG
  obtain ⟨W₀, hW₀⟩ := W.exists_whiteNoise_of_terminalSpatialLaw K (hc₀ ▸ hc (Nat.zero_le n))
    hcut hL₀m (hLi.congr hL₀.symm) (fun _ => le_max_left _ _)
    ((integral_congr_ae hL₀).trans hmeanL) hL₀p hG
  let FL := F.ofLikelihood hLm hLp
  let W' : WhiteNoise FL :=
    { value := W₀.value
      adapted := W₀.adapted
      gaussian := fun j R a => by
        change (likelihoodMeasure P L).map _ = _
        rw [← hQ]
        exact W₀.gaussian j R a
      independentFuture := fun r hr j R hR => by
        change Indep (F.filtration r)
          (MeasurableSpace.comap (fun ω i => W₀.value (R i) ω) inferInstance)
          (likelihoodMeasure P L)
        rw [← hQ]
        exact W₀.independentFuture r hr j R hR }
  exact ⟨hLm, hLp, W', hW₀⟩

end SBM
