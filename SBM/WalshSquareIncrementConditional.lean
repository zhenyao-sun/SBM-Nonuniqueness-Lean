import SBM.WalshEnergy

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- On each deterministic cell the centered Walsh square increment
has conditional expectation zero, with the bracket increment on
the exact same time cell. -/
theorem WhiteNoise.condExp_walsh_square_increment (W : WhiteNoise F)
    (g : PredictableL2 F) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    P[(fun ω => (W.walshProcess g t ω - W.walshProcess g s ω) ^ 2 -
      (g.crossEnergy g t ω - g.crossEnergy g s ω)) | F.filtration s] =ᵐ[P] 0 := by
  let N := W.walshProcess g
  let V := g.crossEnergy g
  let L := W.crossCompensated g g
  let C (ω : Ω) := N s ω ^ 2 + V s ω
  have hL (r : ℝ) (hr : 0 ≤ r) : Integrable (L r) P :=
    (W.crossCompensated_martingale g g).integrable ⟨r, hr⟩
  have hLcond : P[L t | F.filtration s] =ᵐ[P] L s :=
    (W.crossCompensated_martingale g g).condExp_ae_eq
      (i := ⟨s, hs⟩) (j := ⟨t, hs.trans hst⟩) hst
  have hNS : MemLp (N s) 2 P := W.memLp_walshProcess g s
  have hNT : MemLp (N t) 2 P := W.memLp_walshProcess g t
  have hM := W.walshProcess_martingale g
  have hC : Integrable C P := hNS.integrable_sq.add (g.integrable_crossEnergy g s)
  have hCm : StronglyMeasurable[F.filtration s] C :=
    (((hM.adapted s).measurable.pow_const 2).add
      (g.measurable_crossEnergy g s)).stronglyMeasurable
  have hProdI : Integrable (N s * N t) P := hNS.integrable_mul hNT
  have hProd := condExp_mul_of_stronglyMeasurable_left (hM.adapted s) hProdI (hM.integrable t)
  have hScalar := condExp_smul (μ := P) (2 : ℝ) (N s * N t) (F.filtration s)
  have hSub := condExp_sub (hL t (hs.trans hst)) (hProdI.const_mul 2) (F.filtration s)
  have hAdd := condExp_add ((hL t (hs.trans hst)).sub (hProdI.const_mul 2)) hC (F.filtration s)
  change P[L t - (2 : ℝ) • (N s * N t) | F.filtration s] =ᵐ[P] _ at hSub
  change P[(L t - (2 : ℝ) • (N s * N t)) + C | F.filtration s] =ᵐ[P] _ at hAdd
  have hCcond := condExp_of_stronglyMeasurable (F.filtration.le s) hCm hC
  have hAlg : (fun ω => (N t ω - N s ω) ^ 2 - (V t ω - V s ω)) =
      (L t - (2 : ℝ) • (N s * N t)) + C := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, C,
      L, WhiteNoise.crossCompensated, N, V]
    ring
  change P[(fun ω => (N t ω - N s ω) ^ 2 - (V t ω - V s ω)) | F.filtration s] =ᵐ[P] 0
  rw [hAlg]
  filter_upwards [hAdd, hSub, hScalar, hProd, hLcond, hM.condExp_ae_eq hst] with ω ha hb hc hd he hf
  have hComp : P[(2 : ℝ) • (N s * N t) | F.filtration s] ω = 2 * (N s ω * N s ω) := by
    rw [hc, Pi.smul_apply, smul_eq_mul, hd, Pi.mul_apply, hf]
  have hDiff : P[L t - (2 : ℝ) • (N s * N t) | F.filtration s] ω =
      L s ω - 2 * (N s ω * N s ω) := by
    exact hb.trans (congrArg₂ (· - ·) he hComp)
  calc
    _ = P[L t - (2 : ℝ) • (N s * N t) | F.filtration s] ω +
        P[C | F.filtration s] ω := ha
    _ = _ := by
      rw [hDiff, hCcond, Pi.zero_apply]
      simp only [L, WhiteNoise.crossCompensated, C, N, V]
      ring

end SBM
