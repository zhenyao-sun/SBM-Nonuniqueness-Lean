import SBM.ControlledMildPullback
import SBM.RegularizedReplayUniqueness

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
variable {F : StochasticBasis Ω P} {F' : StochasticBasis Ξ Q}

/-- A self-consistent stopped replay on one deterministic interval. Its
data and almost-sure identities can be transported together. -/
structure LocalReplay (W : WhiteNoise F) (η s m D a : ℝ) (w : ℝ → ℝ)
    (d : BoundedPredictableField F) (B : ℝ → Ω → ℝ) where
  coordinate : ℝ → Ω → ℝ
  field : Field Ω
  rate : Ω → ℝ → ℝ
  stopping : Ω → ℝ
  stoppingTime : IsStoppingTime F.filtration stopping
  stopping_mem : ∀ ω, stopping ω ∈ Icc s (s + m)
  stopping_test : ∀ᵐ ω ∂P, stopping ω = sourceStopTime m s D (fun t => coordinate t ω) (rate ω)
  coordinate_continuous : ∀ ω, ContinuousOn (fun t => coordinate t ω) (Icc s (s + m))
  coordinate_equation : ∀ᵐ ω ∂P, ∀ t ∈ Icc s (stopping ω),
    coordinate t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (coordinate r ω)
  rate_integrable : ∀ ω, IntervalIntegrable (rate ω) volume s (s + m)
  rate_formula : ∀ᵐ ω ∂P, ∀ r, rate ω r = ∫ y, w y * regularizedCoeff η (field ω r y)
  control_predictable : Measurable[F.predictable] (fun z : Ω × SpaceTime =>
    stopControl stopping (clippedTiltControl s (s + m) a coordinate w) z.1 z.2.1 z.2.2)
  field_predictable : Measurable[F.predictable] (fun z : Ω × SpaceTime => field z.1 z.2.1 z.2.2)
  moment_bound : ∃ M : ℝ, ∀ p : SpaceTime, p.1 ≤ s + m →
    Integrable (fun ω => field ω p.1 p.2 ^ 2) P ∧ (∫ ω, field ω p.1 p.2 ^ 2 ∂P) ≤ M
  mild : ∀ t > 0, t ≤ s + m → ∀ x,
    ControlledMildAt W η d (stopControl stopping (clippedTiltControl s (s + m) a coordinate w)) field t x

namespace LocalReplay

/-- The explicit stopped construction yields a replay for a supplied
continuous adapted coordinate. -/
theorem exists_of_coordinate {W : WhiteNoise F} {η s m : ℝ} (hη : 0 < η) (hs : 0 ≤ s)
    (hm : 0 < m) (D a : ℝ) (d : BoundedPredictableField F) {w : ℝ → ℝ}
    (hw : Measurable w) (hwi : Integrable w) {R : ℝ} (hR : 0 ≤ R)
    (hwb : ∀ y, |w y| ≤ R) (B : ℝ → Ω → ℝ)
    (hBm : ∀ t ≥ 0, Measurable[F.filtration t] (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω)) :
    Nonempty (LocalReplay W η s m D a w d B) := by
  obtain ⟨_, C, _, v, _, G, τ, hτ, hτs, hCc, hGi, hcm, hCeq, _, _, _, hTest, hG, hv, _, hM,
    _, hMild⟩ :=
    W.exists_regularized_stoppedTiltReplay_withCoordinate hη hs hm D a d hw hwi hR hwb B hBm hBc
  obtain ⟨M, _, hb⟩ := hM (s + m)
  exact ⟨⟨C, v, G, τ, hτ, hτs, hTest, hCc, ae_of_all _ hCeq, hGi, hG, hcm, hv,
    ⟨M, hb⟩, fun t ht _ x => hMild t ht x⟩⟩

/-- If two realizations use indistinguishable driving coordinates on
the interval, they agree on the stop and at every fixed field site. -/
theorem ae_eq {W : WhiteNoise F} {η s m D a : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (hm : 0 < m)
    {w : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hwb : ∀ y, |w y| ≤ R)
    {d : BoundedPredictableField F} {B C : ℝ → Ω → ℝ}
    (U : LocalReplay W η s m D a w d B) (V : LocalReplay W η s m D a w d C)
    (hBC : ∀ᵐ ω ∂P, ∀ t ∈ Icc s (s + m), B t ω = C t ω) :
    (U.stopping =ᵐ[P] V.stopping) ∧
      ∀ t > 0, t ≤ s + m → ∀ x, (fun ω => U.field ω t x) =ᵐ[P] fun ω => V.field ω t x := by
  obtain ⟨Mu, hMu⟩ := U.moment_bound
  obtain ⟨Mv, hMv⟩ := V.moment_bound
  have hCeq : ∀ᵐ ω ∂P, ∀ t ∈ Icc s (V.stopping ω),
      V.coordinate t ω = B t ω + ∫ r in s..t, clippedTiltDrift a (V.coordinate r ω) := by
    filter_upwards [V.coordinate_equation, hBC] with ω he hbc t ht
    rw [he t ht, hbc t ⟨ht.1, ht.2.trans (V.stopping_mem ω).2⟩]
  exact W.regularized_replay_ae_eq hη hs hm D a d hR hwb U.coordinate_continuous
    V.coordinate_continuous U.rate_integrable V.rate_integrable U.rate_formula V.rate_formula
    U.stopping_mem V.stopping_mem U.stopping_test V.stopping_test U.stoppingTime V.stoppingTime
    U.coordinate_equation hCeq V.control_predictable U.field_predictable V.field_predictable
    hMu hMv U.mild V.mild

/-- A replay on one filtered noise space pulls back to a replay on an
arbitrary filtered realization of that noise. -/
noncomputable def pullback {W : WhiteNoise F} {W' : WhiteNoise F'} {η s m D a : ℝ}
    (hs : 0 ≤ s) {w : ℝ → ℝ} {d : BoundedPredictableField F} {d' : BoundedPredictableField F'}
    {B : ℝ → Ω → ℝ} (U : LocalReplay W η s m D a w d B)
    {ψ : Ξ → Ω} (hψ : MeasurePreserving ψ Q P)
    (hF : ∀ t ≥ 0, Measurable[F'.filtration t, F.filtration t] ψ)
    (hvalue : ∀ r, W'.value r =ᵐ[Q] W.value r ∘ ψ) (hd : d'.val = d.val ∘ ψ) :
    LocalReplay W' η s m D a w d' (fun t => B t ∘ ψ) where
  coordinate t := U.coordinate t ∘ ψ
  field := U.field ∘ ψ
  rate := U.rate ∘ ψ
  stopping := U.stopping ∘ ψ
  stoppingTime := by
    intro t
    by_cases ht : 0 ≤ t
    · exact hF t ht (U.stoppingTime t)
    · rw [show {ω : Ξ | (U.stopping ∘ ψ) ω ≤ t} = ∅ from
          eq_empty_iff_forall_notMem.mpr fun ω h =>
            ht (hs.trans ((U.stopping_mem (ψ ω)).1.trans h))]
      exact @MeasurableSet.empty Ξ (F'.filtration t)
  stopping_mem ω := U.stopping_mem (ψ ω)
  stopping_test := Tendsto.eventually hψ.quasiMeasurePreserving.tendsto_ae U.stopping_test
  coordinate_continuous ω := U.coordinate_continuous (ψ ω)
  coordinate_equation := Tendsto.eventually hψ.quasiMeasurePreserving.tendsto_ae U.coordinate_equation
  rate_integrable ω := U.rate_integrable (ψ ω)
  rate_formula := Tendsto.eventually hψ.quasiMeasurePreserving.tendsto_ae U.rate_formula
  control_predictable := U.control_predictable.comp (StochasticBasis.measurable_predictableSample hF)
  field_predictable := U.field_predictable.comp (StochasticBasis.measurable_predictableSample hF)
  moment_bound := by
    obtain ⟨M, hM⟩ := U.moment_bound
    refine ⟨M, fun p hp => ?_⟩
    have hi : Integrable (fun ω => U.field ω p.1 p.2 ^ 2) P := (hM p hp).1
    refine ⟨hψ.integrable_comp_of_integrable hi, ?_⟩
    have hmeas : AEStronglyMeasurable (fun ω => U.field ω p.1 p.2 ^ 2) (Q.map ψ) :=
      hψ.map_eq.symm ▸ hi.aestronglyMeasurable
    have he := integral_map hψ.measurable.aemeasurable hmeas
    rw [hψ.map_eq] at he
    exact he.ge.trans (hM p hp).2
  mild t ht htT x := (U.mild t ht htT x).pullback hψ hF hvalue hd

end LocalReplay
end SBM
