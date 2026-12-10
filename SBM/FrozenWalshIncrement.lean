import SBM.WalshMartingale

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Restrict a predictable Walsh integrand to times after a deterministic
cut. The positive-time intensity excludes all nonpositive times. -/
noncomputable def PredictableL2.afterTime (G : PredictableL2 F) (a : ℝ) : PredictableL2 F :=
  G.restrict (timeCut Ω a)ᶜ (F.predictable_timeCut a).compl

/-- The process of the restricted integrand is the same-noise increment. -/
theorem WhiteNoise.walshProcess_afterTime (W : WhiteNoise F) (G : PredictableL2 F)
    {a t : ℝ} (hat : a ≤ t) :
    W.walshProcess (G.afterTime a) t =ᵐ[P] fun ω => W.walshProcess G t ω - W.walshProcess G a ω := by
  let H := G.afterTime a
  have hVal : (H.restrictTime t).val =ᵐ[noiseProductMeasure P]
      fun z => 1 * (G.restrictTime t).val z + (-1) * (G.restrictTime a).val z := by
    apply ae_of_all
    intro z
    have hSub (hz : z ∈ timeCut Ω a) : z ∈ timeCut Ω t :=
      ⟨hz.1, ⟨hz.2.1.1, hz.2.1.2.trans hat⟩, hz.2.2⟩
    change (timeCut Ω t).indicator ((timeCut Ω a)ᶜ.indicator G.val) z =
      1 * (timeCut Ω t).indicator G.val z + (-1) * (timeCut Ω a).indicator G.val z
    by_cases ha : z ∈ timeCut Ω a
    · simp [ha, hSub ha]
    · by_cases ht : z ∈ timeCut Ω t
      · simp [ha, ht]
      · simp [ha, ht]
  have hInt := W.walshIntegral.linear 1 (-1) (G.restrictTime t) (G.restrictTime a) (H.restrictTime t) hVal
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at hInt
  filter_upwards [W.walshProcess_ae_eq H t, W.walshProcess_ae_eq G t, W.walshProcess_ae_eq G a,
    Lp.coeFn_sub (W.walshIntegral.integral (G.restrictTime t))
      (W.walshIntegral.integral (G.restrictTime a))] with ω h₁ h₂ h₃ h₄
  rw [h₁, hInt, h₄, Pi.sub_apply, h₂, h₃]

end SBM
