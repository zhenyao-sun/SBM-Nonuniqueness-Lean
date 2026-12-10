import SBM.ShiftedWalshFiniteSum
import SBM.WalshTerminalEnergy

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A finite linear combination of Walsh tests on the supplied noise
is the Walsh process of the corresponding combined integrand. -/
theorem WhiteNoise.walshProcess_finsetLinear (W : WhiteNoise F) {ι : Type*}
    (S : Finset ι) (a : ι → ℝ) (g : ι → PredictableL2 F) (t : ℝ) :
    W.walshProcess (PredictableL2.finsetLinear S a g) t =ᵐ[P]
      fun ω => ∑ i ∈ S, a i * W.walshProcess (g i) t ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let J := PredictableL2.finsetLinear ∅ a g
    have hZ : W.walshIntegral.integral (J.restrictTime t) = 0 := by
      simpa only [zero_smul, add_zero] using
        W.walshIntegral.linear 0 0 J J (J.restrictTime t) (ae_of_all _ fun p => by
          simp [J, PredictableL2.finsetLinear, PredictableL2.restrictTime, PredictableL2.restrict])
    simpa only [Finset.sum_empty] using
      (W.walshProcess_ae_eq J t).trans (hZ ▸ Lp.coeFn_zero ℝ 2 P)
  | @insert i S hi ih =>
    let J := PredictableL2.finsetLinear (insert i S) a g
    let K := PredictableL2.finsetLinear S a g
    let Jt := J.restrictTime t
    let Kt := K.restrictTime t
    let Gi := (g i).restrictTime t
    have hInt : W.walshIntegral.integral Jt =
        a i • W.walshIntegral.integral Gi + W.walshIntegral.integral Kt := by
      simpa only [one_smul] using W.walshIntegral.linear (a i) 1 Gi Kt Jt
        (ae_of_all _ (fun z => by
          change (timeCut Ω t).indicator J.val z =
            a i * (timeCut Ω t).indicator (g i).val z + 1 * (timeCut Ω t).indicator K.val z
          by_cases hz : z ∈ timeCut Ω t <;>
            simp [J, K, PredictableL2.finsetLinear, hz, hi]))
    filter_upwards [W.walshProcess_ae_eq J t, W.walshProcess_ae_eq K t,
      W.walshProcess_ae_eq (g i) t, ih,
      Lp.coeFn_add (a i • W.walshIntegral.integral Gi) (W.walshIntegral.integral Kt),
      Lp.coeFn_smul (a i) (W.walshIntegral.integral Gi)] with ω hJ hK hG hSum hAdd hSm
    change W.walshProcess J t ω = W.walshIntegral.integral Jt ω at hJ
    change W.walshProcess K t ω = W.walshIntegral.integral Kt ω at hK
    change W.walshProcess (g i) t ω = W.walshIntegral.integral Gi ω at hG
    change W.walshProcess J t ω = _
    rw [hJ, hInt, hAdd, Pi.add_apply, hSm, Pi.smul_apply, smul_eq_mul, ← hG, ← hK, hSum,
      Finset.sum_insert hi]

end SBM
