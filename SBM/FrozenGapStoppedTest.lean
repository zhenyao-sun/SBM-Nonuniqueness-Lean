import SBM.StoppedReplayTestIdentity

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The actual stopped tested-field version has its original drift and
the reciprocal gap drift under the terminal likelihood. The centered
term is a genuine martingale on the same filtered space. -/
theorem WhiteNoise.exists_frozenGap_stopped_test (W : WhiteNoise F)
    {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (g k : PredictableL2 F)
    (hk : ∀ z, z.2.1 ∈ Ioc 0 a → k.val z = 0)
    {M : ℝ → Ω → ℝ} (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hM₀ : ∀ t ω, 0 ≤ M t ω)
    (hMm : ∀ t ≥ a, Measurable[F.filtration t] (M t))
    (hMw : ∀ t ∈ Icc a T, M t =ᵐ[P] fun ω => M a ω + W.walshProcess k t ω)
    {A : Set Ω} (hA : MeasurableSet[F.filtration a] A)
    {ε δ : ℝ} (hε : 0 < ε) (hStart : ∀ ω ∈ A, ε ≤ M a ω) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (H : ℝ → Ω → ℝ) (init : Ω → ℝ) (b : Ω → ℝ → ℝ)
    (hb : ∀ᵐ ω ∂P, IntervalIntegrable (b ω) volume 0 T)
    (hEq : ∀ t ∈ Icc 0 T, H t =ᵐ[P] fun ω =>
      init ω + W.walshProcess g t ω + ∫ r in 0..t, b ω r) :
    let ℱ : Filtration (Icc a T) mΩ := ⟨fun t => F.filtration t, fun _ _ h => F.filtration.mono h,
      fun t => F.filtration.le t⟩
    ∃ (D : ℝ → Ω → ℝ) (τ : Ω → ℝ) (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω),
      let Q := likelihoodMeasure P (D T)
      let gτ := g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)
      (∀ ω, τ ω ∈ Icc a T) ∧ (∀ ω r, r ∈ Icc a (τ ω) → δ ≤ D r ω) ∧
      (∀ t ∈ Icc a T, ∀ ω ∈ A, D t ω = M t ω / M a ω) ∧
      Martingale (fun t : Icc a T => D t) ℱ P ∧ (∀ ω, 0 ≤ D T ω) ∧
      (∫ ω, D T ω ∂P) = 1 ∧ Q.real {ω | τ ω < T} ≤ 2 * δ ∧
      ∃ (V : ℝ → Ω → ℝ) (N : Icc a T → Ω → ℝ),
        (∀ᵐ ω ∂P, ContinuousOn (fun t => V t ω) (Icc 0 T)) ∧
        (∀ t ∈ Icc 0 T, V t =ᵐ[P] H t) ∧ Martingale N ℱ Q ∧
        ∀ t : Icc a T, (fun ω => V (min (t : ℝ) (τ ω)) ω) =ᵐ[Q] fun ω => init ω + N t ω +
          (∫ r in 0..(t : ℝ), if r ≤ τ ω then b ω r else 0) +
          ∫ r in a..(t : ℝ), A.indicator (fun ω' => k.crossRate gτ ω' r / M r ω') ω := by
  intro ℱ
  obtain ⟨D, τ, hτ, hτ₀, hτB, hCap, hD, hM, hD₀, hMean, hDown, hTilt⟩ :=
    W.exists_frozen_gap_tiltedWalsh ha haT k hk hMc hM₀ hMm hMw hA hε hStart hδ hδ₁
  let Q := likelihoodMeasure P (D T)
  let gτ := g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)
  obtain ⟨V, hV, hPoint, hStopped⟩ :=
    W.exists_continuous_stopped_tested_version hτ hτ₀ (ha.trans haT) g H init b hb hEq
  let N (t : Icc a T) (ω : Ω) := W.walshProcess gτ t ω -
    ∫ r in a..(t : ℝ), A.indicator (fun ω' => k.crossRate gτ ω' r / M r ω') ω
  have hQ : Q ≪ P := withDensity_absolutelyContinuous _ _
  refine ⟨D, τ, hτ, hτ₀, hτB, hCap, hD, hM, hD₀, hMean, hDown,
    V, N, hV, hPoint, hTilt g, ?_⟩
  intro t
  filter_upwards [(hStopped t ⟨ha.trans t.property.1, t.property.2⟩).filter_mono hQ.ae_le] with ω hω
  rw [hω]
  change init ω + W.walshProcess gτ t ω + _ = _
  unfold N
  ring

end SBM
