import SBM.FrozenSharedStoppedTest

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A moving test confined to an observation interval can use the
same stopped integrand and terminal likelihood as the other tests.
The stochastic centered term is a martingale up to the full tilt horizon. -/
theorem WhiteNoise.exists_interval_tested_version_on_frozen_stop (W : WhiteNoise F)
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
    {S : ℝ} (haS : a ≤ S)
    (H : ℝ → Ω → ℝ) (init : Ω → ℝ) (b : Ω → ℝ → ℝ)
    (hb : ∀ᵐ ω ∂P, IntervalIntegrable (b ω) volume a S)
    (hEq : ∀ t ∈ Icc a S, H t =ᵐ[P] fun ω =>
      init ω + W.walshProcess g t ω + ∫ r in a..t, b ω r) :
    let ℱ : Filtration (Icc a T) mΩ := ⟨fun t => F.filtration t, fun _ _ h => F.filtration.mono h,
      fun t => F.filtration.le t⟩
    let Q := likelihoodMeasure P (D T)
    let gτ := g.restrict {z | z.2.1 ≤ τ z.1}
      (F.predictable_throughStoppingTime hτ (fun ω => ha.trans (hτI ω).1))
    ∃ (V : ℝ → Ω → ℝ) (N : Icc a T → Ω → ℝ),
      (∀ᵐ ω ∂P, ContinuousOn (fun t => V t ω) (Icc a S)) ∧
      (∀ t ∈ Icc a S, V t =ᵐ[P] H t) ∧ Martingale N ℱ Q ∧
      (∀ ω, N ⟨a, le_rfl, haT⟩ ω = W.walshProcess gτ a ω) ∧
      ∀ t : Icc a T, (t : ℝ) ≤ S →
        (fun ω => V (min (t : ℝ) (τ ω)) ω) =ᵐ[Q] fun ω => init ω + N t ω +
          (∫ r in a..(t : ℝ), if r ≤ τ ω then b ω r else 0) +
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
  obtain ⟨Y, Z, hYc, _, hY, hZ, hStop⟩ := W.exists_continuous_stopped_walshProcess hτ hτ₀ g
  let V (t : ℝ) (ω : Ω) := init ω + Y t ω + ∫ r in a..t, b ω r
  let N (t : Icc a T) (ω : Ω) := W.walshProcess gτ t ω -
    ∫ r in a..(t : ℝ), d ω * k.crossRate gτ ω r / D r ω
  refine ⟨V, N, ?_, ?_, hN, fun ω => by simp [N], ?_⟩
  · filter_upwards [hb] with ω hbi
    have hc := intervalIntegral.continuousOn_primitive_interval' hbi
      (left_mem_uIcc (a := a) (b := S))
    have hc' : ContinuousOn (fun t => ∫ r in a..t, b ω r) (Icc a S) := by
      simpa only [uIcc_of_le haS] using hc
    exact (continuousOn_const.add (hYc ω).1.continuousOn).add hc'
  · intro t ht
    filter_upwards [hY t, hEq t ht] with ω hy he
    simp only [V, hy, he]
  · intro t ht
    have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [hQP.ae_le hStop, hQP.ae_le (hZ t)] with ω hs hz
    have hMin : a ≤ min (t : ℝ) (τ ω) := le_min t.2.1 (hτI ω).1
    have hCut : (∫ r in a..min (t : ℝ) (τ ω), b ω r) =
        ∫ r in a..(t : ℝ), if r ≤ τ ω then b ω r else 0 := by
      rw [intervalIntegral.integral_of_le hMin, intervalIntegral.integral_of_le t.2.1]
      have hE : Ioc a (min (t : ℝ) (τ ω)) = Ioc a (t : ℝ) ∩ Iic (τ ω) := by ext r; simp
      rw [hE, inter_comm, ← Measure.restrict_restrict measurableSet_Iic]
      exact (integral_indicator measurableSet_Iic).symm
    change init ω + Y (min (t : ℝ) (τ ω)) ω + _ = _
    rw [← hs t, hz, hCut]
    unfold N
    ring

end SBM
