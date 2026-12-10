import SBM.BoundedCompensatorPrimitive
import SBM.FrozenGapTestCompensation

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 1200000 in
/-- A terminal-gap tilt with a bounded stopped rate has a continuous
adapted compensator with a deterministic Lipschitz constant. -/
theorem WhiteNoise.exists_frozenGap_Lipschitz_compensation (W : WhiteNoise F)
    {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (g k : PredictableL2 F)
    (hk : ∀ z, z.2.1 ∈ Ioc 0 a → k.val z = 0)
    {d : Ω → ℝ} (hd : StronglyMeasurable[F.filtration a] d) {B : ℝ} (hB : ∀ ω, ‖d ω‖ ≤ B)
    {D : ℝ → Ω → ℝ} (hD₀ : ∀ ω, 0 ≤ D T ω) (hMean : (∫ ω, D T ω ∂P) = 1)
    (hDm : ∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0))
    (hD : ∀ t ∈ Icc a T, D t =ᵐ[P] fun ω => 1 + d ω * W.walshProcess k t ω)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hCut : ∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)),
      d z.1 * k.crossRate g z.1 z.2 ≠ 0 → δ ≤ D z.2 z.1) :
    let Q := likelihoodMeasure P (D T)
    let ℱ : Filtration (Icc a T) mΩ := ⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h,
      fun r => F.filtration.le r⟩
    Martingale (fun r : Icc a T => D r) ℱ P →
    (∀ᵐ z ∂Q.prod (volume.restrict (Ioc a T)), |d z.1 * k.crossRate g z.1 z.2 / D z.2 z.1| ≤ C) →
    ∃ A : ℝ → Ω → ℝ, A a = 0 ∧
      (∀ t ∈ Icc a T, StronglyMeasurable[F.filtration t] (A t)) ∧
      (∀ r ∈ Icc a T, ∀ s ∈ Icc r T, ∀ ω, |A s ω - A r ω| ≤ C * (s - r)) ∧
      (∀ t ∈ Icc a T, A t =ᵐ[Q] fun ω => ∫ r in a..t, d ω * k.crossRate g ω r / D r ω) ∧
      Martingale (fun t : Icc a T => W.walshProcess g t - A t) ℱ Q := by
  intro Q ℱ hMart hRate
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hMart.integrable ⟨T, haT, le_rfl⟩) (ae_of_all _ hD₀) hMean
  let b (ω : Ω) (r : ℝ) := d ω * k.crossRate g ω r / D r ω
  have hb (t : ℝ) (ht : t ∈ Icc a T) : Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then b z.1 z.2 else 0) := by
    convert (k.measurable_history_scaled_crossRate g ha ht.1 hd).div (hDm t ht) using 1
    funext z
    by_cases hz : z.2 ≤ t <;> simp [b, hz]
  obtain ⟨A, hAa, hAm, hAl, hAe⟩ :=
    exists_lipschitz_compensator_primitive F.filtration haT hC b hb hRate
  have hN := W.frozenGap_test_tilted ha haT g k hk hd hB hD₀ hMean hDm hD hδ hCut hMart
  have he (t : Icc a T) : (W.walshProcess g t - A t) =ᵐ[Q]
      fun ω => W.walshProcess g t ω - ∫ r in a..(t : ℝ), b ω r :=
    (hAe t t.2).mono fun ω h => by simp only [Pi.sub_apply, h]
  refine ⟨A, hAa, hAm, hAl, hAe, fun t => ?_, fun s t hst => ?_⟩
  · exact ((W.walshProcess_martingale g).adapted t).sub (hAm t t.2)
  · exact (condExp_congr_ae (he t)).trans
      ((hN.2 s t hst).trans (he s).symm)

end SBM
