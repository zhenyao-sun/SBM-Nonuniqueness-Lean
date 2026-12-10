import SBM.StoppedTiltedPartitionIsometry
import SBM.WalshSquareIncrementConditional

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 1600000 in
/-- A compensated Walsh process on a deterministic slab retains the
exact expected bracket under terminal size bias. The reference-law
fourth moment bound is used only on deterministic subintervals. -/
theorem WhiteNoise.compensated_walsh_isometry (W : WhiteNoise F) (g : PredictableL2 F)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    {D : Ω → ℝ} (hD : Measurable D) (hD₀ : ∀ ω, 0 ≤ D ω)
    (hD₂ : MemLp D 2 P) (hDmean : (∫ ω, D ω ∂P) = 1)
    (A : ℝ → Ω → ℝ) {L C : ℝ} (hC : 0 ≤ C)
    (hAm : ∀ r ∈ Icc a t, StronglyMeasurable[F.filtration r] (A r))
    (hAL : ∀ r ∈ Icc a t, ∀ s ∈ Icc r t, ∀ ω, |A s ω - A r ω| ≤ L * (s - r)) :
    let Q := likelihoodMeasure P D
    let ℱ : Filtration (Icc a t) mΩ := ⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h,
      fun r => F.filtration.le r⟩
    let N (r : ℝ) := W.walshProcess g r - A r
    (∀ r ∈ Icc a t, MemLp (N r) 2 Q) →
    Martingale (fun r : Icc a t => N r) ℱ Q →
    (∀ r ∈ Icc a t, ∀ s ∈ Icc r t,
      let X (ω : Ω) := W.walshProcess g s ω - W.walshProcess g r ω
      let B (ω : Ω) := g.crossEnergy g s ω - g.crossEnergy g r ω
      Integrable (fun ω => X ω ^ 4) P ∧ Integrable (fun ω => B ω ^ 2) P ∧
        (∫ ω, X ω ^ 4 ∂P) + (∫ ω, B ω ^ 2 ∂P) ≤ C * (s - r) ^ 2) →
    (∫ ω, (N t ω - N a ω) ^ 2 ∂Q) = ∫ ω, g.crossEnergy g t ω - g.crossEnergy g a ω ∂Q := by
  intro Q ℱ N hNi hN hBudget
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD₂.integrable (by norm_num)) (ae_of_all _ hD₀) hDmean
  let nCells (n : ℕ) := n + 1
  let len := t - a
  have hlen : 0 ≤ len := sub_nonneg.mpr hat
  let δ (n : ℕ) := len / (n + 1 : ℝ)
  have hδ (n : ℕ) : 0 ≤ δ n := div_nonneg hlen (by positivity)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have he : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
      change Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop at hh
      simpa only [Nat.cast_add, Nat.cast_one] using hh
    exact tendsto_const_nhds.div_atTop he
  let ε (n : ℕ) := L ^ 2 * len * δ n
  have hε (n : ℕ) : 0 ≤ ε n := mul_nonneg (mul_nonneg (sq_nonneg _) hlen) (hδ n)
  have hεlim : Tendsto ε atTop (𝓝 0) := by simpa only [mul_zero] using hδlim.const_mul (L ^ 2 * len)
  let r (n i : ℕ) := a + δ n * (min i (nCells n) : ℕ)
  have hStart (n : ℕ) : r n 0 = a := by simp [r]
  have hEnd (n : ℕ) : r n (nCells n) = t := by
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [r, nCells, min_self, Nat.cast_add, Nat.cast_one, δ, div_mul_cancel₀ _ hne, len]
    ring
  have hMono (n : ℕ) : Monotone (r n) := by
    intro i j hij
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_min_right (nCells n) hij) (hδ n)) _
  have hR (n i : ℕ) : r n i ∈ Icc a t := by
    refine ⟨le_add_of_nonneg_right (mul_nonneg (hδ n) (Nat.cast_nonneg _)), ?_⟩
    rw [← hEnd n]
    dsimp only [r]
    rw [min_self]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right i (nCells n)) (hδ n)) _
  have hCell (n i : ℕ) (hi : i < nCells n) : r n (i + 1) - r n i = δ n := by
    simp only [r, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi), Nat.cast_succ]
    ring
  have hBsum (n : ℕ) : (∑ i ∈ Finset.range (nCells n), δ n) = len := by
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, nCells, Nat.cast_add, Nat.cast_one, δ,
      mul_comm ((n : ℝ) + 1), div_mul_cancel₀ _ hne]
  let F' (n : ℕ) : Filtration ℕ mΩ :=
    ⟨fun i => F.filtration (r n i), fun _ _ h => F.filtration.mono (hMono n h),
      fun i => F.filtration.le (r n i)⟩
  let X (n i : ℕ) (ω : Ω) := W.walshProcess g (r n (i + 1)) ω - W.walshProcess g (r n i) ω
  let B (n i : ℕ) (ω : Ω) := g.crossEnergy g (r n (i + 1)) ω - g.crossEnergy g (r n i) ω
  let Z (n i : ℕ) (ω : Ω) := N (r n (i + 1)) ω - N (r n i) ω
  let A' (n i : ℕ) (ω : Ω) := A (r n (i + 1)) ω - A (r n i) ω
  have hTel (n : ℕ) (f : ℝ → ℝ) :
      (∑ i ∈ Finset.range (nCells n), (f (r n (i + 1)) - f (r n i))) = f t - f a := by
    rw [Finset.sum_range_sub (fun i => f (r n i)), hEnd, hStart]
  have hCellMom (n i : ℕ) (hi : i < nCells n) :=
    hBudget (r n i) (hR n i) (r n (i + 1)) ⟨hMono n (Nat.le_succ i), (hR n (i + 1)).2⟩
  have hM := W.walshProcess_martingale g
  refine tilted_partition_isometry hD hD₀ hD₂ hDmean F' nCells X B Z A'
    (fun n _ => δ n) (fun ω => N t ω - N a ω) (fun ω => g.crossEnergy g t ω - g.crossEnergy g a ω)
    hC δ ε hδ hδlim hε hεlim (fun n _ _ => ⟨hδ n, le_rfl⟩)
    (fun n => (hBsum n).le) ?_ ?_ (fun n i hi => (hCellMom n i hi).1)
    (fun n i hi => (hCellMom n i hi).2.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n i _
    exact (hM.adapted _).sub ((hM.adapted _).mono (F.filtration.mono (hMono n (Nat.le_succ i))))
  · intro n i _
    have hm (j : ℕ) := (g.measurable_crossEnergy g (r n j)).stronglyMeasurable
    exact (hm (i + 1)).sub ((hm i).mono (F.filtration.mono (hMono n (Nat.le_succ i))))
  · intro n i hi
    simpa only [X, B, hCell n i hi] using (hCellMom n i hi).2.2
  · intro n i _
    exact W.condExp_walsh_square_increment g (ha.trans (hR n i).1) (hMono n (Nat.le_succ i))
  · exact fun n => ae_of_all _ fun ω => hTel n (fun r => g.crossEnergy g r ω)
  · intro n i _
    exact (hN.adapted ⟨r n (i + 1), hR n (i + 1)⟩).sub
      ((hN.adapted ⟨r n i, hR n i⟩).mono (F.filtration.mono (hMono n (Nat.le_succ i))))
  · exact fun n i _ => (hNi _ (hR n (i + 1))).sub (hNi _ (hR n i))
  · intro n i _
    let s : Icc a t := ⟨r n i, hR n i⟩
    let u : Icc a t := ⟨r n (i + 1), hR n (i + 1)⟩
    have hs : s ≤ u := hMono n (Nat.le_succ i)
    have he := condExp_sub (hN.integrable u) (hN.integrable s) (ℱ s)
    filter_upwards [he, hN.condExp_ae_eq hs] with ω h₁ h₂
    change Q[N u - N s | ℱ s] ω = 0
    rw [h₁, Pi.sub_apply, h₂, condExp_of_stronglyMeasurable (ℱ.le s) (hN.adapted s)
      (hN.integrable s), sub_self]
  · exact fun n => ae_of_all _ fun ω => hTel n (fun r => N r ω)
  · intro n i _
    exact (((hAm _ (hR n (i + 1))).mono (F.filtration.le _)).sub
      ((hAm _ (hR n i)).mono (F.filtration.le _))).aestronglyMeasurable
  · intro n i _
    exact ae_of_all _ fun ω => by simp only [X, Z, A', N, Pi.sub_apply, Pi.add_apply]; ring
  · intro n
    refine ae_of_all _ fun ω => ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (nCells n), (L * δ n) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by
          simpa only [A', hCell n i (Finset.mem_range.mp hi)] using
            hAL (r n i) (hR n i) (r n (i + 1)) ⟨hMono n (Nat.le_succ i), (hR n (i + 1)).2⟩ ω) 2
      _ = ε n := by
        have he : (nCells n : ℝ) * δ n = len := by simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hBsum n
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp only [ε]
        calc
          _ = L ^ 2 * ((nCells n : ℝ) * δ n) * δ n := by ring
          _ = _ := by rw [he]

end SBM
