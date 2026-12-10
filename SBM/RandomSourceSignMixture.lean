import SBM.RandomSourceReplay
import SBM.StoppedSignWhiteNoise

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal
open SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 900000 in
/-- A bounded proposal center known at the start has the actual
two-threshold stopping likelihoods. Their mixture preserves the sample
law, and the sign is fair on the entire start-time sigma algebra. -/
theorem WhiteNoise.exists_randomCenter_sourceSign_mixture (W : WhiteNoise F)
    {η s m D R Rw RX : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (hm : 0 < m) (hD : 0 < D)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X) (hXb : ∀ ω, |X ω| ≤ RX)
    {w : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L w) (hR : 0 ≤ R)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ} (hU : ∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) :
    ∃ (Y : ℝ → Ω → ℝ) (G : Ω → ℝ → ℝ) (plus minus : Ω → ℝ)
      (hp : Measurable plus) (hm' : Measurable minus)
      (hp₀ : ∀ᵐ ω ∂P, 0 < plus ω) (hm₀ : ∀ᵐ ω ∂P, 0 < minus ω)
      (hQp : IsProbabilityMeasure (likelihoodMeasure P plus))
      (hQm : IsProbabilityMeasure (likelihoodMeasure P minus))
      (kplus kminus : PredictableL2 F)
      (Wplus : WhiteNoise (F.ofLikelihood hp hp₀)) (Wminus : WhiteNoise (F.ofLikelihood hm' hm₀)),
      letI := hQp
      letI := hQm
      let τ (ω : Ω) := sourceStopTime m s D (fun t => Y t ω) (G ω)
      (∀ᵐ ω ∂P, ∀ r, G ω r = ∫ y, sourceBump m (X ω) w y * regularizedCoeff η (u ω r y)) ∧
      IsStoppingTime F.filtration τ ∧
      (∀ ω, IntervalIntegrable (G ω) volume s (s + m)) ∧
      (∀ t ≥ 0, Measurable[F.filtration t] (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧
      (∀ t, Y t =ᵐ[P] W.walshProcess
        (PredictableL2.ofStartMeasurableBump hs (le_add_of_nonneg_right hm.le) hm hX
          hL.continuous.measurable hunit) t) ∧
      (∀ e : Bool,
        let a : ℝ := if e then 1 else -1
        let L := if e then plus else minus
        let k := if e then kplus else kminus
        Measurable[F.filtration (s + m)] L ∧
        P[L | F.filtration s] =ᵐ[P] 1 ∧
        (∀ᵐ ω ∂P, 1 / 2 ≤ L ω ∧ L ω ≤ 3 / 2) ∧
        (L =ᵐ[P] fun ω => denominator a (tilt D) (Real.sqrt m) (Y (τ ω) ω)) ∧
        (∀ r ∈ Ioc (0 : ℝ) (s + m), ∀ᵐ ω ∂P, ∀ y,
          k.val (ω, r, y) =
            ((a * tilt D / Real.sqrt m) /
              max (1 / 2) (denominator a (tilt D) (Real.sqrt m) (Y (min r (τ ω)) ω))) *
              (if r ∈ Ioc s (s + m) ∧ r ≤ τ ω then sourceBump m (X ω) w y else 0)) ∧
        (∀ z, z.2.1 ∉ Ioc 0 (s + m) → k.val z = 0)) ∧
      (∀ r, Wplus.value r =ᵐ[P] W.shiftedWalshValue kplus r.predictableIndicator) ∧
      (∀ r, Wminus.value r =ᵐ[P] W.shiftedWalshValue kminus r.predictableIndicator) ∧
      (∀ t ≤ s + m, P[plus | F.filtration t] =ᵐ[P] fun ω =>
        denominator 1 (tilt D) (Real.sqrt m) (Y (min t (τ ω)) ω)) ∧
      (∀ t ≤ s + m, P[minus | F.filtration t] =ᵐ[P] fun ω =>
        denominator (-1) (tilt D) (Real.sqrt m) (Y (min t (τ ω)) ω)) ∧
      (sourceSignChoice P plus minus).map Prod.snd = P ∧
      (∀ (e : Bool) (A : Set Ω), MeasurableSet[F.filtration s] A →
        sourceSignChoice P plus minus ({e} ×ˢ A) = (1 / 2 : ℝ≥0∞) * P A) ∧
      (sourceSignChoice P plus minus).map
        (fun p : Bool × Ω => (p.1, if p.1 then Wplus.canonicalSample p.2 else Wminus.canonicalSample p.2)) =
        ((1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)).prod gaussianNoiseMeasure := by
  have hsT : s ≤ s + m := le_add_of_nonneg_right hm.le
  let w' (ω : Ω) := sourceBump m (X ω) w
  have hw'm : Measurable[(F.filtration s).prod inferInstance] (uncurry w') := by
    letI : MeasurableSpace Ω := F.filtration s
    change Measurable (fun z : Ω × ℝ =>
      m ^ (-(1 / 4 : ℝ)) * w ((z.2 - X z.1) / Real.sqrt m))
    exact (hL.continuous.measurable.comp ((measurable_snd.sub (hX.comp measurable_fst)).div_const _)).const_mul _
  obtain ⟨E, _, hEi, hEL, hEnv⟩ := exists_randomCenter_bump_envelope hm hXb hw₀ hRw hwb
  obtain ⟨G, hG, hGm, hGi⟩ :=
    F.exists_randomWeight_occupationRate hs hsT u hu hU hη hw'm hEi hEnv
  obtain ⟨Y, hYm, hYc, hY₀, hYe, _⟩ :=
    W.exists_startMeasurable_bumpBrownian hs hsT hm hR hX hL hw₀ hunit
  let g := PredictableL2.ofStartMeasurableBump hs hsT hm hX hL.continuous.measurable hunit
  let τ (ω : Ω) := sourceStopTime m s D (fun t => Y t ω) (G ω)
  have hτ : IsStoppingTime F.filtration τ :=
    isStoppingTime_sourceStopTime F.filtration hm (fun t ht => hYm t (hs.trans ht.1))
      (fun ω => (hYc ω).continuousOn) hGm hGi
  have hτs (ω : Ω) : τ ω ∈ Icc s (s + m) :=
    (clampedFirstHit_spec hsT (fun _ h => h.1)).1
  have hbound : ∀ᵐ ω ∂P, |(tilt D / Real.sqrt m) * Y (τ ω) ω| ≤ 1 / 2 := by
    filter_upwards [hY₀] with ω h₀
    have hcap := (sourceStopTime_caps hm hD (hYc ω).continuousOn
      (show Y s ω = 0 from h₀) (hGi ω) (τ ω) ⟨(hτs ω).1, le_rfl⟩).1
    obtain ⟨h₁, h₂⟩ := denominator_bounds (e := 1) (by norm_num) hD (Real.sqrt_pos.mpr hm) hcap
    rw [abs_le]
    have hre : denominator 1 (tilt D) (Real.sqrt m) (Y (τ ω) ω) =
        1 + (tilt D / Real.sqrt m) * Y (τ ω) ω := by unfold denominator; ring
    rw [hre] at h₁ h₂
    constructor <;> linarith
  have hbnd (ω : Ω) (r : ℝ) (_ : r ∈ Ioc (0 : ℝ) (s + m)) (y : ℝ) :
      |g.val (ω, r, y)| ≤ |E y| := by
    change |spatialWeightIntegrand (w' ω) s (s + m) (r, y)| ≤ |E y|
    by_cases hr : r ∈ Ioc s (s + m)
    · simpa only [spatialWeightIntegrand, indicator_of_mem hr] using hEnv ω y
    · simp only [spatialWeightIntegrand, indicator_of_notMem hr, abs_zero]
      exact abs_nonneg _
  obtain ⟨plus, minus, hp, hm', hp₀, hm₀, hQp, hQm, kp, km, Wp, Wm, hk, hWp, hWm,
    hpC, hmC, hMarginal, hPast, hProduct⟩ :=
    W.exists_stoppedSign_whiteNoise g Y hYc hYe hτ hs hsT (fun ω => (hτs ω).1)
      (fun ω => (hτs ω).2) hY₀ hbound hEL hbnd
  refine ⟨Y, G, plus, minus, hp, hm', hp₀, hm₀, hQp, hQm, kp, km, Wp, Wm,
    hG, hτ, hGi, hYm, hYc, hYe, ?_, hWp, hWm, hpC, hmC, hMarginal, hPast, hProduct⟩
  intro e
  obtain ⟨hEnd, hStart, hLb, hLterm, hFormula, hOutside⟩ := hk e
  refine ⟨hEnd, hStart, hLb, hLterm, ?_, hOutside⟩
  intro r hr
  filter_upwards [hFormula r hr] with ω hω y
  rw [hω y]
  congr 1
  change (if r ≤ τ ω then spatialWeightIntegrand (w' ω) s (s + m) (r, y) else 0) =
    (if r ∈ Ioc s (s + m) ∧ r ≤ τ ω then w' ω y else 0)
  by_cases hrt : r ≤ τ ω
  · by_cases hwin : r ∈ Ioc s (s + m)
    · rw [if_pos hrt, if_pos ⟨hwin, hrt⟩, spatialWeightIntegrand, indicator_of_mem hwin]
    · rw [if_pos hrt, if_neg (fun h => hwin h.1), spatialWeightIntegrand, indicator_of_notMem hwin]
  · rw [if_neg hrt, if_neg (fun h => hrt h.2)]

end SBM
