import SBM.CenteredSquarePartitionEnergy
import SBM.CompensatedPartitionEnergy
import SBM.LikelihoodEnergyConvergence

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace SBM

set_option maxHeartbeats 1250000 in
/-- A stopped Walsh test under a square-integrable terminal tilt
retains its energy once the drift compensation is a martingale.
The reference fourth-moment bounds control the partition limit
and the squared drift increments vanish under the tilted law. -/
theorem tilted_partition_isometry
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} (hD : Measurable D) (hD₀ : ∀ ω, 0 ≤ D ω)
    (hD₂ : MemLp D 2 P) (hDmean : (∫ ω, D ω ∂P) = 1)
    (ℱ : ℕ → Filtration ℕ mΩ) (l : ℕ → ℕ)
    (X B Z A : ℕ → ℕ → Ω → ℝ) (b : ℕ → ℕ → ℝ) (V J : Ω → ℝ)
    {C K : ℝ} (hC : 0 ≤ C)
    (δ ε : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hε : ∀ n, 0 ≤ ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (hb : ∀ n i, i < l n → 0 ≤ b n i ∧ b n i ≤ δ n)
    (hBudget : ∀ n, ∑ i ∈ Finset.range (l n), b n i ≤ K)
    (hXm : ∀ n i, i < l n → StronglyMeasurable[ℱ n (i + 1)] (X n i))
    (hBm : ∀ n i, i < l n → StronglyMeasurable[ℱ n (i + 1)] (B n i))
    (hXi : ∀ n i, i < l n → Integrable (fun ω => X n i ω ^ 4) P)
    (hBi : ∀ n i, i < l n → Integrable (fun ω => B n i ω ^ 2) P)
    (hMom : ∀ n i, i < l n → (∫ ω, X n i ω ^ 4 ∂P) + (∫ ω, B n i ω ^ 2 ∂P) ≤ C * b n i ^ 2)
    (hCenter : ∀ n i, i < l n →
      P[(fun ω => X n i ω ^ 2 - B n i ω) | ℱ n i] =ᵐ[P] 0)
    (hJ : ∀ n, (fun ω => ∑ i ∈ Finset.range (l n), B n i ω) =ᵐ[P] J)
    (hZm : ∀ n i, i < l n → StronglyMeasurable[ℱ n (i + 1)] (Z n i)) :
    let Q := likelihoodMeasure P D
    (∀ n i, i < l n → MemLp (Z n i) 2 Q) →
    (∀ n i, i < l n → Q[Z n i | ℱ n i] =ᵐ[Q] 0) →
    (∀ n, (fun ω => ∑ i ∈ Finset.range (l n), Z n i ω) =ᵐ[Q] V) →
    (∀ n i, i < l n → AEStronglyMeasurable (A n i) Q) →
    (∀ n i, i < l n → X n i =ᵐ[Q] Z n i + A n i) →
    (∀ n, ∀ᵐ ω ∂Q, (∑ i ∈ Finset.range (l n), A n i ω ^ 2) ≤ ε n) →
    (∫ ω, V ω ^ 2 ∂Q) = ∫ ω, J ω ∂Q := by
  intro Q hZi hZc hSum hAme hXA hDrift
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD₂.integrable (by norm_num)) (ae_of_all _ hD₀) hDmean
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  let U (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range (l n), (X n i ω ^ 2 - B n i ω)
  have ⟨hUi, hUlim⟩ := centered_square_partition_tendsto ℱ l X B b hC δ hδ hδlim hb
    hBudget hXm hBm hXi hBi hMom hCenter
  have hIntLp (Z₀ : Ω → ℝ) (hZ₀ : MemLp Z₀ 2 P) : Integrable Z₀ Q := by
    change Integrable Z₀ (P.withDensity (fun ω => ENNReal.ofReal (D ω)))
    apply (integrable_withDensity_iff_integrable_smul' hD.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [ENNReal.toReal_ofReal (hD₀ _), smul_eq_mul] using hD₂.integrable_mul hZ₀
  have hJI : MemLp J 2 P := by
    have hi (i : ℕ) (hi : i ∈ Finset.range (l 0)) : MemLp (B 0 i) 2 P :=
      (memLp_two_iff_integrable_sq
        (((hBm 0 i (Finset.mem_range.mp hi)).mono ((ℱ 0).le (i + 1))).aestronglyMeasurable)).mpr
        (hBi 0 i (Finset.mem_range.mp hi))
    exact (memLp_finset_sum _ hi).ae_eq (hJ 0)
  have hUi' (n : ℕ) : MemLp (U n) 2 P := hUi n
  have hLim : Tendsto (fun n => ∫ ω, U n ω ∂Q) atTop (𝓝 0) := by
    have he := tendsto_integral_likelihood_of_meanSquare hD hD₀ hD₂ U (fun _ => 0)
      hUi' (memLp_const 0) (by simpa only [sub_zero] using hUlim)
    simpa only [integral_zero] using he
  have hEq (n : ℕ) : (fun ω => ∑ i ∈ Finset.range (l n), (Z n i ω + A n i ω) ^ 2) =ᵐ[Q]
      fun ω => U n ω + J ω := by
    have hk : ∀ᵐ ω ∂Q, ∀ i < l n, X n i ω = Z n i ω + A n i ω := by
      rw [ae_all_iff]
      intro i
      by_cases hi : i < l n
      · exact (hXA n i hi).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => (hi h).elim
    filter_upwards [hk, hac.ae_le (hJ n)] with ω hω hJω
    rw [← hJω]
    dsimp only [U]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hω i (Finset.mem_range.mp hi), sub_add_cancel]
  refine compensated_partition_energy ℱ l Z A V hZm hZi hZc hSum hAme ε hε hεlim hDrift ?_
  have he (n : ℕ) : (∫ ω, (∑ i ∈ Finset.range (l n), (Z n i ω + A n i ω) ^ 2) ∂Q) =
      (∫ ω, U n ω ∂Q) + ∫ ω, J ω ∂Q :=
    (integral_congr_ae (hEq n)).trans (integral_add (hIntLp _ (hUi' n)) (hIntLp _ hJI))
  simp_rw [he]
  simpa only [zero_add] using hLim.add_const (∫ ω, J ω ∂Q)

end SBM
