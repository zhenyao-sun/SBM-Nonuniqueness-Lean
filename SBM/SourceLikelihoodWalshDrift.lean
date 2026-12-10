import SBM.RegularizedSourceLikelihood
import SBM.TiltedWalshDrift

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

open SelectionSignedSourceMass

/-- For the stopped source likelihood, every Walsh test admits the
explicit reciprocal-denominator drift correction under the likelihood
measure. The asserted conclusion is the martingale identity. -/
theorem WhiteNoise.exists_sourceLikelihood_correctedWalsh
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : StochasticBasis Ω P} (W : WhiteNoise F) (g h : PredictableL2 F)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    (Y : ℝ → Ω → ℝ) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t) {T m D e : ℝ}
    {L : Ω → ℝ} (hLm : Measurable L) (hLi : Integrable L P)
    (hL₀ : ∀ ω, 0 ≤ L ω) (hmean : (∫ ω, L ω ∂P) = 1)
    (hLb : ∀ᵐ ω ∂P, 1 / 2 ≤ L ω ∧ L ω ≤ 3 / 2)
    (hcond : ∀ t ≤ T, P[L | F.filtration t] =ᵐ[P] fun ω =>
      denominator e (tilt D) (Real.sqrt m) (Y (min t (τ ω)) ω)) :
    ∃ k : PredictableL2 F,
      (∀ r ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P, ∀ y,
        k.val (ω, r, y) =
          ((e * tilt D / Real.sqrt m) /
            max (1 / 2) (denominator e (tilt D) (Real.sqrt m) (Y (min r (τ ω)) ω))) *
            (if r ≤ τ ω then g.val (ω, r, y) else 0)) ∧
      Martingale (fun t : Icc (0 : ℝ) T => W.walshProcess h t - k.crossEnergy h t)
        (F.intervalFiltration T) (likelihoodMeasure P L) := by
  let g₀ := g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)
  let a := e * tilt D / Real.sqrt m
  have hden (z : ℝ) : 1 + a * z = denominator e (tilt D) (Real.sqrt m) z := by
    unfold a denominator
    ring
  have hstop (t : ℝ) : W.walshProcess g₀ t =ᵐ[P] fun ω => Y (min t (τ ω)) ω :=
    W.walshProcess_stopped_ae_eq hτ hτ₀ g Y hYc hYe t
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (fun ω => 1 + a * W.walshProcess g₀ t ω) =ᵐ[P] P[L | F.filtration t] := by
    have heq : (fun ω => 1 + a * W.walshProcess g₀ t ω) =ᵐ[P] fun ω =>
        denominator e (tilt D) (Real.sqrt m) (Y (min t (τ ω)) ω) := by
      filter_upwards [hstop t] with ω hω
      rw [hω, hden]
    exact heq.trans (hcond t ht.2).symm
  obtain ⟨Z, k, hZe, hk, hM⟩ := W.exists_affineLikelihood_walshDrift g₀ h a T
    hLm hLi hL₀ hmean (M := 3 / 2) (by norm_num) hLb hD
  refine ⟨k, ?_, hM⟩
  intro r hr
  filter_upwards [(hZe r).trans (hstop r)] with ω hω y
  rw [hk]
  change (if r ∈ Ioc (0 : ℝ) T then (a / max (1 / 2) (1 + a * Z r ω)) * g₀.val (ω, r, y) else 0) = _
  rw [if_pos hr, hω, hden]
  change _ * ({z | z.2.1 ≤ τ z.1} : Set (Ω × SpaceTime)).indicator g.val (ω, r, y) = _
  by_cases hτr : r ≤ τ ω <;> simp [Set.indicator, hτr, a]

end SBM
