import SBM.ShiftedWalshValue

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Finite linear combinations of predictable Walsh integrands. -/
noncomputable def PredictableL2.finsetLinear {ι : Type*} (S : Finset ι)
    (a : ι → ℝ) (g : ι → PredictableL2 F) : PredictableL2 F where
  val := fun z => ∑ i ∈ S, a i * (g i).val z
  predictable := by
    letI : MeasurableSpace (Ω × SpaceTime) := F.predictable
    exact Finset.measurable_sum _ (fun i _ => (g i).predictable.const_mul (a i))
  squareIntegrable := memLp_finset_sum _ (fun i _ => (g i).squareIntegrable.const_mul (a i))

/-- The shifted Walsh value respects finite representations of an
integrand on the probability–space-time product measure. -/
theorem WhiteNoise.shiftedWalshValue_finsetLinear (W : WhiteNoise F) (k : PredictableL2 F)
    {ι : Type*} (S : Finset ι) (a : ι → ℝ) (g : ι → PredictableL2 F) (j : PredictableL2 F)
    (hval : j.val =ᵐ[noiseProductMeasure P] fun z => ∑ i ∈ S, a i * (g i).val z) :
    W.shiftedWalshValue k j =ᵐ[P] fun ω => ∑ i ∈ S, a i * W.shiftedWalshValue k (g i) ω := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    have h₀ : j.val =ᵐ[noiseProductMeasure P] fun z => 0 * j.val z + 0 * j.val z := by
      simpa only [Finset.sum_empty, zero_mul, add_zero] using hval
    simpa only [Finset.sum_empty, zero_mul, add_zero] using
      W.shiftedWalshValue_linear k 0 0 j j j h₀
  | @insert i S hi ih =>
    let q := PredictableL2.finsetLinear S a g
    have hval' : j.val =ᵐ[noiseProductMeasure P] fun z => a i * (g i).val z + 1 * q.val z := by
      simpa only [Finset.sum_insert hi, one_mul, q, PredictableL2.finsetLinear] using hval
    have he := W.shiftedWalshValue_linear k (a i) 1 (g i) q j hval'
    filter_upwards [he, ih q (ae_of_all _ fun _ => rfl)] with ω hω hq
    rw [hω, hq, one_mul, Finset.sum_insert hi]

end SBM
