import SBM.ChronologicalLikelihoodFuture
import SBM.GaussianGridIncrements
import SBM.ShiftedWalshFiniteSum
import SBM.ShiftedWalshIntegral
import SBM.ShiftedSpatialValue
import SBM.WhiteNoiseWeightLimit
import SBM.FiniteVectorIndependence

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped BigOperators ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 950000 in
/-- On the full chronological likelihood, the finite sum of the
disjoint stopped drifts subtracts exactly the corresponding local
drift on each slot and gives Gaussian spatial increments on the grid. -/
theorem WhiteNoise.hasShiftedSpatialLaw_chronological (W : WhiteNoise F)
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
    W.HasShiftedSpatialLaw (PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) k)
      (likelihoodMeasure P (chronologicalDensity D n)) (hc₀ ▸ hc (Nat.zero_le n)) := by
  let T := clock n
  have h0 (i : ℕ) : 0 ≤ clock i := hc₀ ▸ hc (Nat.zero_le i)
  let K := PredictableL2.finsetLinear (Finset.range n) (fun _ => 1) k
  let Qn := likelihoodMeasure P (chronologicalDensity D n)
  have hDm (j : ℕ) : Measurable (D j) := (hD j).mono (F.filtration.le _) le_rfl
  letI : IsProbabilityMeasure Qn := likelihoodMeasure_isProbability
    (chronologicalDensity_integrable D hDm hbound n)
    ((chronologicalDensity_mem_Icc D hbound n).mono fun _ h =>
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n).trans h.1)
    (chronologicalDensity_integral_eq_one F.filtration clock hc D hD hbound hmean n)
  have hcomp (i : ℕ) (hi : i < n) (z : Ω × SpaceTime)
      (hz : z.2.1 ∈ Ioc (clock i) (clock (i + 1))) : K.val z = (k i).val z := by
    change (∑ j ∈ Finset.range n, (1 : ℝ) * (k j).val z) = _
    simp only [one_mul]
    refine Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) ?_
    intro j hj hji
    apply hsupp j (Finset.mem_range.mp hj) z
    intro hjz
    rcases lt_or_gt_of_ne hji with h | h
    · exact (not_lt_of_ge (hjz.2.trans (hc h))) hz.1
    · exact (not_lt_of_ge (hz.2.trans (hc h))) hjz.1
  intro w hw hW s hs t ht hst
  let Y := W.shiftedSpatialValue K (h0 n) hw hW
  have hY (r : ℝ) : Measurable[F.filtration r] (Y r) := W.shiftedSpatialValue_measurable K (h0 n) hw hW r
  have hgrid (i : ℕ) (hi : i < n) {a b : ℝ} (hia : clock i ≤ a) (hab : a ≤ b) (hbi : b ≤ clock (i + 1)) :
      HasLaw (Y b - Y a) (gaussianReal 0 ((∫ y, w y ^ 2) * (b - a)).toNNReal) Qn ∧
        Indep ((borel ℝ).comap (Y b - Y a)) (F.filtration a) Qn := by
    have ha : 0 ≤ a := (h0 i).trans hia
    have hbT : b ≤ T := hbi.trans (hc hi)
    have hD₀ : ∀ᵐ ω ∂P, 0 < D i ω :=
      (hbound i).mono fun _ h => (by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1
    have hDb : ∀ᵐ ω ∂P, D i ω ≤ 3 / 2 := (hbound i).mono fun _ h => h.2
    have hDi : Integrable (D i) P := by
      refine (integrable_const (3 / 2 : ℝ)).mono' (hDm i).aestronglyMeasurable ?_
      filter_upwards [hbound i, hD₀] with ω hω hpos
      simpa only [Real.norm_eq_abs, abs_of_pos hpos] using hω.2
    have hDi₁ : (∫ ω, D i ω ∂P) = 1 := by
      rw [← integral_condExp (F.filtration.le (clock i)), integral_congr_ae (hmean i)]
      simp
    let Qi := likelihoodMeasure P (D i)
    letI : IsProbabilityMeasure Qi := likelihoodMeasure_isProbability hDi
      (hD₀.mono fun _ h => h.le) hDi₁
    let Fi := F.ofLikelihood (hDm i) hD₀
    obtain ⟨C, hC, hE, W', hW'⟩ := hlocal i hi
    let g : PredictableL2 F := PredictableL2.ofSpatialWeight ha hab hw hW
    let g' : PredictableL2 Fi := PredictableL2.ofSpatialWeight ha hab hw hW
    have hlaw := W'.spatialWeight_law_indep ha hab hw hW
    have hQiP : Qi ≪ P := withDensity_absolutelyContinuous _ _
    have hshift : (W'.walshIntegral.integral g' : Ω → ℝ) =ᵐ[P] W.shiftedWalshValue (k i) g :=
      W.walshIntegral_likelihood_ae_eq (hDm i) hD₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hDb
        (k i) hC hE W' hW' g g' rfl
    have hKe : W.shiftedWalshValue K g =ᵐ[P] W.shiftedWalshValue (k i) g := by
      apply ae_of_all
      intro ω
      unfold WhiteNoise.shiftedWalshValue
      congr 1
      apply integral_congr_ae
      apply ae_of_all
      intro p
      change K.val (ω, p) * spatialWeightIntegrand w a b p =
        (k i).val (ω, p) * spatialWeightIntegrand w a b p
      by_cases hp : p.1 ∈ Ioc a b
      · rw [hcomp i hi _ ⟨hia.trans_lt hp.1, hp.2.trans hbi⟩]
      · rw [spatialWeightIntegrand, indicator_of_notMem hp, mul_zero, mul_zero]
    have hdiff : (W'.walshIntegral.integral g' : Ω → ℝ) =ᵐ[Qi] (Y b - Y a) := by
      exact ((hshift.trans hKe.symm).trans
        (W.shiftedWalshValue_spatialWeight_ae_eq K ha hab hbT hw hW)).filter_mono hQiP.ae_le
    have hX : Measurable[F.filtration (clock (i + 1))] (Y b - Y a) :=
      (W.shiftedSpatialValue_increment_measurable K (h0 n) hw hW hab).mono (F.filtration.mono hbi) le_rfl
    have hXlaw : HasLaw (Y b - Y a) (gaussianReal 0 ((∫ y, w y ^ 2) * (b - a)).toNNReal) Qi := by
      simpa only [mul_comm] using hlaw.1.congr hdiff.symm
    have hXI : Indep ((borel ℝ).comap (Y b - Y a)) (F.filtration a) Qi :=
      indep_comap_congr_ae hlaw.2 hdiff.symm
    obtain ⟨hXn, hIn⟩ := chronologicalLikelihood_law_indep clock hc D hD hbound hmean hi hia
      (hab.trans hbi) hX hXI
    exact ⟨⟨hXn.aemeasurable, hXn.map_eq.trans hXlaw.map_eq⟩, hIn⟩
  exact gaussianIncrement_law_indep_of_grid F.filtration clock Y hY
    (integral_nonneg fun _ => sq_nonneg _) n (fun i hi _ _ => hgrid i hi)
    (by simpa only [hc₀] using hs.1) hst ht.2

end SBM
