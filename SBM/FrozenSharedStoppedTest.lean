import SBM.StoppedReplayTestIdentity
import SBM.FrozenGapTestCompensation

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A single terminal tilt and a single imposed stop can be reused
for each tested field. The drift and cross rate are those of its
actual stopped integrand. -/
theorem WhiteNoise.exists_tested_version_on_frozen_stop (W : WhiteNoise F)
    {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (g k : PredictableL2 F)
    (hk : ∀ z, z.2.1 ∈ Ioc 0 a → k.val z = 0)
    {d : Ω → ℝ} (hd : StronglyMeasurable[F.filtration a] d) {B : ℝ} (hdB : ∀ ω, ‖d ω‖ ≤ B)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P)
    (hD₀ : ∀ ω, 0 ≤ D T ω) (hMean : (∫ ω, D T ω ∂P) = 1)
    (hDm : ∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0))
    (hDnoise : ∀ t ∈ Icc a T, D t =ᵐ[P] fun ω => 1 + d ω * W.walshProcess k t ω)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτI : ∀ ω, τ ω ∈ Icc a T)
    {δ : ℝ} (hδ : 0 < δ)
    (hCap : ∀ ω r, d ω ≠ 0 → r ∈ Icc a (τ ω) → δ ≤ D r ω)
    (H : ℝ → Ω → ℝ) (init : Ω → ℝ) (b : Ω → ℝ → ℝ)
    (hb : ∀ᵐ ω ∂P, IntervalIntegrable (b ω) volume 0 T)
    (hEq : ∀ t ∈ Icc 0 T, H t =ᵐ[P] fun ω =>
      init ω + W.walshProcess g t ω + ∫ r in 0..t, b ω r) :
    let ℱ : Filtration (Icc a T) mΩ := ⟨fun t => F.filtration t, fun _ _ h => F.filtration.mono h,
      fun t => F.filtration.le t⟩
    let Q := likelihoodMeasure P (D T)
    let gτ := g.restrict {z | z.2.1 ≤ τ z.1}
      (F.predictable_throughStoppingTime hτ (fun ω => ha.trans (hτI ω).1))
    ∃ (V : ℝ → Ω → ℝ) (N : Icc a T → Ω → ℝ),
      (∀ᵐ ω ∂P, ContinuousOn (fun t => V t ω) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, V t =ᵐ[P] H t) ∧ Martingale N ℱ Q ∧
      ∀ t : Icc a T, (fun ω => V (min (t : ℝ) (τ ω)) ω) =ᵐ[Q] fun ω => init ω + N t ω +
        (∫ r in 0..(t : ℝ), if r ≤ τ ω then b ω r else 0) +
        ∫ r in a..(t : ℝ), d ω * k.crossRate gτ ω r / D r ω := by
  intro ℱ Q gτ
  have hτ₀ (ω : Ω) : 0 ≤ τ ω := ha.trans (hτI ω).1
  have hCut : ∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)),
      d z.1 * k.crossRate gτ z.1 z.2 ≠ 0 → δ ≤ D z.2 z.1 := by
    have hTime : ∀ᵐ z ∂P.prod (volume.restrict (Ioc a T)), z.2 ∈ Ioc a T :=
      (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2
        (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hTime] with z hz hne
    have hd0 : d z.1 ≠ 0 := fun he => hne (by rw [he, zero_mul])
    have hbefore : z.2 ≤ τ z.1 := by
      by_contra! hafter
      apply hne
      have hzero : k.crossRate gτ z.1 z.2 = 0 := by
        simp [PredictableL2.crossRate, gτ, PredictableL2.restrict, hafter.not_ge]
      rw [hzero, mul_zero]
    exact hCap z.1 z.2 hd0 ⟨hz.1.le, hbefore⟩
  have hDensity : Martingale (fun t : Icc a T => D t) ℱ P :=
    ⟨fun t => hD.adapted t, fun s t hst => hD.condExp_ae_eq hst⟩
  have hN := W.frozenGap_test_tilted ha haT gτ k hk hd hdB hD₀ hMean hDm hDnoise hδ hCut hDensity
  obtain ⟨V, hVc, hVeq, hs⟩ :=
    W.exists_continuous_stopped_tested_version hτ hτ₀ (ha.trans haT) g H init b hb hEq
  refine ⟨V, _, hVc, hVeq, hN, ?_⟩
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  intro t
  filter_upwards [hQP.ae_le (hs t ⟨ha.trans t.2.1, t.2.2⟩)] with ω he
  rw [he]
  ring

end SBM
