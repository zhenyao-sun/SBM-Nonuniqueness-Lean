import SBM.FrozenWalshCombination

open MeasureTheory Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The predictable integrand of a finite prefix of weighted tests. -/
def PredictableL2.prefixSum (g : ℕ → PredictableL2 F) : ℕ → PredictableL2 F
  | 0 => ⟨0, measurable_const, MemLp.zero⟩
  | n + 1 => (prefixSum g n).addScaled (g n) 1

omit [IsProbabilityMeasure P] in
theorem PredictableL2.prefixSum_val (g : ℕ → PredictableL2 F) (n : ℕ) (p : Ω × SpaceTime) :
    (prefixSum g n).val p = ∑ i ∈ Finset.range n, (g i).val p := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => simp only [prefixSum, addScaled, one_mul, Finset.sum_range_succ, ih]

/-- Summing a finite prefix commutes with evaluating its Walsh
integral at a deterministic time. -/
theorem WhiteNoise.walshProcess_prefixSum (W : WhiteNoise F) (g : ℕ → PredictableL2 F) (n : ℕ) (t : ℝ) :
    W.walshProcess (PredictableL2.prefixSum g n) t =ᵐ[P] fun ω =>
      ∑ i ∈ Finset.range n, W.walshProcess (g i) t ω := by
  induction n with
  | zero =>
      let z := PredictableL2.prefixSum g 0
      have hz : W.walshIntegral.integral (z.restrictTime t) = 0 := by
        simpa only [zero_smul, add_zero] using
          W.walshIntegral.linear 0 0 z z (z.restrictTime t) (ae_of_all _ fun p => by
            change (timeCut Ω t).indicator (fun _ => 0) p = _
            simp)
      simpa only [Finset.range_zero, Finset.sum_empty] using
        (W.walshProcess_ae_eq z t).trans (hz ▸ Lp.coeFn_zero ℝ 2 P)
  | succ n ih =>
      filter_upwards [W.walshProcess_add_scaled (PredictableL2.prefixSum g n) (g n) 1 t, ih]
        with ω he hsum
      change W.walshProcess ((PredictableL2.prefixSum g n).addScaled (g n) 1) t ω = _
      rw [he, one_mul, hsum, Finset.sum_range_succ]

end SBM
