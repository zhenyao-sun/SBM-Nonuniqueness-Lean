import SBM.RegularizedResponseRateBound

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 1200000 in
/-- The shared growth floor and normalization of the gap give a
scale-uniform stopped mass expectation for the actual Walsh rate. -/
theorem WhiteNoise.exists_uniform_response_mass_on_shared_stop
    (W : WhiteNoise F) {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (g k : PredictableL2 F)
    (hg₀ : ∀ p, p.2.1 ∈ Ioc 0 a → g.val p = 0)
    (hk₀ : ∀ p, p.2.1 ∈ Ioc 0 a → k.val p = 0)
    {d : Ω → ℝ} (hd : StronglyMeasurable[F.filtration a] d) {L : ℝ} (hdB : ∀ ω, ‖d ω‖ ≤ L)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P)
    (hD₀ : ∀ ω, 0 ≤ D T ω) (hDT : (∫ ω, D T ω ∂P) = 1)
    (hDm : ∀ t ∈ Icc a T, Measurable[(F.filtration t).prod (borel ℝ)]
      (fun z : Ω × ℝ => if z.2 ≤ t then D z.2 z.1 else 0))
    (hDnoise : ∀ t ∈ Icc a T, D t =ᵐ[P] fun ω => 1 + d ω * W.walshProcess k t ω)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτI : ∀ ω, τ ω ∈ Icc a T)
    {δ : ℝ} (hδ : 0 < δ)
    (hCap : ∀ ω r, d ω ≠ 0 → r ∈ Icc a (τ ω) → δ ≤ D r ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEQ : likelihoodMeasure P (D T) E ≠ 0)
    (J : ℝ → Ω → ℝ) (S : Field Ω)
    (hSm : Measurable (fun p : Ω × SpaceTime => S p.1 p.2.1 p.2.2))
    (hSI : Integrable (fun p : Ω × SpaceTime => S p.1 p.2.1 p.2.2) (P.prod intensity))
    {B : ℝ} (hB : 0 ≤ B)
    (hBudget : ∀ᵐ ω ∂(likelihoodMeasure P (D T))[|E], (∫ p in Ioc a T ×ˢ (univ : Set ℝ), |S ω p.1 p.2| ∂intensity) ≤ B)
    (hRI : ∀ᵐ ω ∂P, IntervalIntegrable (fun r => ∫ x, S ω r x) volume a T)
    (hJ : ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, J t ω = J a ω + W.walshProcess g t ω +
      ∫ r in a..t, ∫ x, S ω r x)
    (hPos : ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, 0 ≤ J t ω)
    {m κ c : ℝ} (hm : 0 < m) (horizon : m + (T - a) ≤ 1)
    (hκ : κ < 1) (hc : 0 < c)
    {j σ U Z : Field Ω} {M : ℝ → Ω → ℝ}
    (hg : g.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator
      (fun p => σ p.1 p.2.1 p.2.2)))
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator
      (fun p => j p.1 p.2.1 p.2.2)))
    (hJmass : ∀ t ω, J t ω = ∫ x, U ω t x)
    (hData : ∀ r ∈ Ioc a T, ∀ᵐ ω ∂P, ω ∈ E → r ≤ τ ω →
        0 < d ω ∧ D r ω = d ω * M r ω ∧
        Integrable (U ω r) ∧ Integrable (Z ω r) ∧
        (∀ᵐ x ∂volume, 0 ≤ U ω r x) ∧ (∀ᵐ x ∂volume, 0 ≤ Z ω r x) ∧
        (∫ x, Z ω r x) = M r ω ∧ c * (m + (r - a)) ^ (1 + κ) ≤ M r ω ∧
        (∀ᵐ x ∂volume, j ω r x ^ 2 ≤ Z ω r x) ∧ (∀ᵐ x ∂volume, σ ω r x ^ 2 ≤ 2 * U ω r x)) :
    let Q₀ := (likelihoodMeasure P (D T))[|E]
    (∀ᵐ ω ∂Q₀, J a ω = 0) →
    ∃ V : ℝ → Ω → ℝ,
      (∀ᵐ ω ∂Q₀, ContinuousOn (V · ω) (Icc a T) ∧ ∀ t ∈ Icc a T, 0 ≤ V t ω) ∧
      (∀ r ∈ Icc a T, V r =ᵐ[Q₀] J r) ∧
      ∀ r ∈ Icc a T, let H (ω : Ω) := V (min r (τ ω)) ω
        Integrable H Q₀ ∧ (∫ ω, H ω ∂Q₀) ≤ 2 * B + (2 * Real.sqrt (2 / c) / (1 - κ)) ^ 2 := by
  intro Q₀ hJ₀
  let Q := likelihoodMeasure P (D T)
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ hD₀) hDT
  letI : IsProbabilityMeasure Q₀ := cond_isProbabilityMeasure hEQ
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hQ₀Q : Q₀ ≪ Q := cond_absolutelyContinuous
  have hQ₀P := hQ₀Q.trans hQP
  have hE₀ : ∀ᵐ ω ∂Q₀, ω ∈ E :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le a _ hE))
  obtain ⟨V, hV, hVeq, hRI, hStop⟩ :=
    W.exists_response_mass_on_shared_stop ha haT g k hg₀ hk₀ hd hdB hD hD₀ hDT hDm
      hDnoise hτ hτI hδ hCap hE hEQ J S hSm hSI hB hBudget hRI hJ hPos hJ₀
  let H (r : ℝ) (ω : Ω) := V (min r (τ ω)) ω
  let gτ := g.restrict {z | z.2.1 ≤ τ z.1}
    (F.predictable_throughStoppingTime hτ (fun ω => ha.trans (hτI ω).1))
  let R (z : Ω × ℝ) := d z.1 * k.crossRate gτ z.1 z.2 / D z.2 z.1
  let G (r : ℝ) := ∫ ω, R (ω, r) ∂Q₀
  have hH₀ (r : ℝ) (hr : r ∈ Icc a T) : 0 ≤ᵐ[Q₀] H r := by
    filter_upwards [hV] with ω hv
    exact hv.2 _ ⟨le_min hr.1 (hτI ω).1, (min_le_left _ _).trans hr.2⟩
  have hbound (r : ℝ) (hr : r ∈ Ioc a T) :
      G r ≤ (Real.sqrt (2 / c) * (m + (r - a)) ^ (-(1 + κ) / 2)) *
        ∫ ω, Real.sqrt (H r ω) ∂Q₀ := by
    have hr' : r ∈ Icc a T := ⟨hr.1.le, hr.2⟩
    have hd' := hd.measurable.mono (F.filtration.le a) le_rfl
    have hD' := (hD.1 r).measurable.mono (F.filtration.le r) le_rfl
    refine (g.response_rate_mean_le k ha hr hm hc (D := U) (Z := Z) (M := M r) hτ (fun ω => (hτI ω).1) hg hk
      hd' hD' (hStop r hr').1 (hH₀ r hr') ?_).2
    filter_upwards [hQ₀P.ae_le (hData r hr), hE₀, hVeq r hr'] with ω hDataω hEω he hrs
    obtain ⟨hdω, hDω, hUI, hZI, hU₀, hZ₀, hMeq, hFloor, hj, hσ⟩ := hDataω hEω hrs
    refine ⟨hdω, hDω, hUI, hZI, hU₀, hZ₀, hMeq, hFloor, hj, hσ, ?_⟩
    change V (min r (τ ω)) ω = _
    rw [min_eq_left hrs, he, hJmass]
  have hGI : IntegrableOn G (Ioc a T) := by
    have h : Integrable R (Q₀.prod (volume.restrict (Ioc a T))) := hRI
    simpa only [G] using h.swap.integral_prod_left
  have h := response_stopped_mass_mean_le haT hm horizon hκ hc
    (H := H) (G := G) (fun r hr => (hStop r hr).1) hH₀ hGI hbound
    (fun r hr => (hStop r hr).2)
  exact ⟨V, hV, hVeq, fun r hr => ⟨(hStop r hr).1, h r hr⟩⟩

end SBM
