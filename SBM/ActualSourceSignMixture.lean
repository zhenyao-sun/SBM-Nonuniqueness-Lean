import SBM.RegularizedSourceShift
import SBM.ShiftedSourceSignLaw
import SBM.SourceStopAgreement

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
open SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- The two actual likelihoods for one deterministic proposal average
to the original sample law. Under their fair-sign mixture, the sign
and the shifted noise record have the exact product law. -/
theorem WhiteNoise.exists_actual_sourceSign_mixture (W : WhiteNoise F)
    {s m D η : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (hD : 0 < D) (hη : 0 < η)
    (x : ℝ) {w : ℝ → ℝ} (hw : Measurable w) (hwi : Integrable w)
    (hunit : (∫ y, w y ^ 2) = 1)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ}
    (hU : ∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hmild : ∀ t > 0, ∀ y, ∃ g : PredictableL2 F,
      g.val = regularizedConvolutionIntegrand η u t y ∧
      ∀ᵐ ω ∂P, u ω t y = heatFlow tent t y + W.walshIntegral.integral g ω) :
    ∃ (plus minus : Ω → ℝ) (hp : Measurable plus) (hm' : Measurable minus)
      (hp₀ : ∀ᵐ ω ∂P, 0 < plus ω) (hm₀ : ∀ᵐ ω ∂P, 0 < minus ω)
      (hQp : IsProbabilityMeasure (likelihoodMeasure P plus))
      (hQm : IsProbabilityMeasure (likelihoodMeasure P minus))
      (Wplus : WhiteNoise (F.ofLikelihood hp hp₀)) (Wminus : WhiteNoise (F.ofLikelihood hm' hm₀)),
      letI := hQp
      letI := hQm
      (sourceSignChoice P plus minus).map Prod.snd = P ∧
      (sourceSignChoice P plus minus).map
        (fun p : Bool × Ω => (p.1, if p.1 then Wplus.canonicalSample p.2 else Wminus.canonicalSample p.2)) =
        ((1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)).prod gaussianNoiseMeasure := by
  obtain ⟨Gp, Yp, plus, _, hp, hp₀, hQp, Wplus, hGp, hGip, _, hYcp, _, _,
    ⟨gp, hgp, hYep⟩, _, hplus, _, _, _, _, _, _⟩ :=
    W.exists_regularized_mild_sourceShift hs hm hD (e := 1) (by norm_num) hη x hw hwi hunit
      u (fun _ => heatFlow tent) hu hU hmild
  obtain ⟨Gm, Ym, minus, _, hm', hm₀, hQm, Wminus, hGm, _, _, hYcm, _, _,
    ⟨gm, hgm, hYem⟩, _, hminus, _, _, _, _, _, _⟩ :=
    W.exists_regularized_mild_sourceShift hs hm hD (e := -1) (by norm_num) hη x hw hwi hunit
      u (fun _ => heatFlow tent) hu hU hmild
  have hgm' : gm = gp := by
    have he : gm.val = gp.val := hgm.trans hgp.symm
    cases gm
    cases gp
    cases he
    rfl
  have hYeq : ∀ᵐ ω ∂P, EqOn (fun t => Yp t ω) (fun t => Ym t ω) (Icc s (s + m)) := by
    apply ae_eqOn_Icc_of_continuousOn
      (ae_of_all _ fun ω => (hYcp ω).continuousOn) (ae_of_all _ fun ω => (hYcm ω).continuousOn)
    intro t _
    exact (hYep t).trans (hgm' ▸ (hYem t).symm)
  let τp (ω : Ω) := sourceStopTime m s D (fun t => Yp t ω) (Gp ω)
  let τm (ω : Ω) := sourceStopTime m s D (fun t => Ym t ω) (Gm ω)
  have hsT : s ≤ s + m := le_add_of_nonneg_right hm.le
  have hτp (ω : Ω) : τp ω ∈ Icc s (s + m) := (clampedFirstHit_spec hsT (fun _ h => h.1)).1
  have hsame : (fun ω => Yp (τp ω) ω) =ᵐ[P] fun ω => Ym (τm ω) ω := by
    filter_upwards [hYeq, hGp, hGm] with ω hω hP hM
    have hG : Gp ω = Gm ω := funext fun r => (hP r).trans (hM r).symm
    have hτ : τm ω = τp ω := sourceStopTime_congr_through hm (hYcp ω).continuousOn (hGip ω)
      (fun t ht => ⟨hω ⟨ht.1, ht.2.trans (hτp ω).2⟩, by rw [hG]⟩)
    rw [hτ]
    exact hω (hτp ω)
  let α := tilt D / Real.sqrt m
  have hpLaw : plus =ᵐ[P] fun ω => 1 + α * Yp (τp ω) ω := by
    filter_upwards [hplus] with ω hω
    change plus ω = denominator 1 (tilt D) (Real.sqrt m) (Yp (τp ω) ω) at hω
    rw [hω]
    unfold denominator α
    ring
  have hmLaw : minus =ᵐ[P] fun ω => 1 - α * Yp (τp ω) ω := by
    filter_upwards [hminus, hsame] with ω hω hEq
    change minus ω = denominator (-1) (tilt D) (Real.sqrt m) (Ym (τm ω) ω) at hω
    rw [hω, ← hEq]
    unfold denominator α
    ring
  letI := hQp
  letI := hQm
  exact ⟨plus, minus, hp, hm', hp₀, hm₀, hQp, hQm, Wplus, Wminus,
    sourceSignChoice_map_sample hp (hp₀.mono fun _ h => h.le) (hm₀.mono fun _ h => h.le) hpLaw hmLaw,
    sourceSignChoice_map_shiftedNoise hp hm' hp₀ hm₀ Wplus Wminus⟩

end SBM
