import SBM.StoppedSourceSignLaw
import SBM.SourceLikelihoodWhiteNoise
import SBM.ShiftedSourceSignLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
open SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 800000 in
/-- Two opposite stopped affine tilts of any predictable source row
with a deterministic L² envelope retain the original sample law and
the joint fair-sign and shifted white-noise law. This applies to
randomly selected source rows. -/
theorem WhiteNoise.exists_stoppedSign_whiteNoise (W : WhiteNoise F)
    (g : PredictableL2 F) (Y : ℝ → Ω → ℝ) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hYe : ∀ t, Y t =ᵐ[P] W.walshProcess g t)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) {s T m D : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hτs : ∀ ω, s ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T)
    (hY₀ : Y s =ᵐ[P] 0) (hbound : ∀ᵐ ω ∂P,
      |(tilt D / Real.sqrt m) * Y (τ ω) ω| ≤ 1 / 2)
    {b : ℝ → ℝ} (hb : MemLp b 2 volume)
    (hbnd : ∀ ω r, r ∈ Ioc (0 : ℝ) T → ∀ y, |g.val (ω, r, y)| ≤ |b y|) :
    ∃ (plus minus : Ω → ℝ) (hp : Measurable plus) (hm : Measurable minus)
      (hp₀ : ∀ᵐ ω ∂P, 0 < plus ω) (hm₀ : ∀ᵐ ω ∂P, 0 < minus ω)
      (hQp : IsProbabilityMeasure (likelihoodMeasure P plus))
      (hQm : IsProbabilityMeasure (likelihoodMeasure P minus))
      (kplus kminus : PredictableL2 F)
      (Wplus : WhiteNoise (F.ofLikelihood hp hp₀)) (Wminus : WhiteNoise (F.ofLikelihood hm hm₀)),
      letI := hQp
      letI := hQm
      (∀ e : Bool,
        let a : ℝ := if e then 1 else -1
        let L := if e then plus else minus
        let k := if e then kplus else kminus
        Measurable[F.filtration T] L ∧
        P[L | F.filtration s] =ᵐ[P] 1 ∧
        (∀ᵐ ω ∂P, 1 / 2 ≤ L ω ∧ L ω ≤ 3 / 2) ∧
        (L =ᵐ[P] fun ω => denominator a (tilt D) (Real.sqrt m) (Y (τ ω) ω)) ∧
        (∀ r ∈ Ioc (0 : ℝ) T, ∀ᵐ ω ∂P, ∀ y,
          k.val (ω, r, y) =
            ((a * tilt D / Real.sqrt m) /
              max (1 / 2) (denominator a (tilt D) (Real.sqrt m) (Y (min r (τ ω)) ω))) *
              (if r ≤ τ ω then g.val (ω, r, y) else 0)) ∧
        (∀ z, z.2.1 ∉ Ioc 0 T → k.val z = 0)) ∧
      (∀ r, Wplus.value r =ᵐ[P] W.shiftedWalshValue kplus r.predictableIndicator) ∧
      (∀ r, Wminus.value r =ᵐ[P] W.shiftedWalshValue kminus r.predictableIndicator) ∧
      (∀ t ≤ T, P[plus | F.filtration t] =ᵐ[P] fun ω =>
        denominator 1 (tilt D) (Real.sqrt m) (Y (min t (τ ω)) ω)) ∧
      (∀ t ≤ T, P[minus | F.filtration t] =ᵐ[P] fun ω =>
        denominator (-1) (tilt D) (Real.sqrt m) (Y (min t (τ ω)) ω)) ∧
      (sourceSignChoice P plus minus).map Prod.snd = P ∧
      (∀ (e : Bool) (A : Set Ω), MeasurableSet[F.filtration s] A →
        sourceSignChoice P plus minus ({e} ×ˢ A) = (1 / 2 : ℝ≥0∞) * P A) ∧
      (sourceSignChoice P plus minus).map
        (fun p : Bool × Ω => (p.1, if p.1 then Wplus.canonicalSample p.2 else Wminus.canonicalSample p.2)) =
        ((1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)).prod gaussianNoiseMeasure := by
  let a := tilt D / Real.sqrt m
  obtain ⟨plus, minus, hpEnd, hmEnd, hpi, hmi, hpnonneg, hmnonneg, hpmean, hmmean, hpLaw, hmLaw,
    hpC, hmC, hMarginal, hPast⟩ :=
    W.exists_stoppedSource_signLaw_at_end g Y hYc hYe hτ hs hsT hτs hτT hY₀ hbound
  have hp : Measurable plus := hpEnd.mono (F.filtration.le T) le_rfl
  have hm : Measurable minus := hmEnd.mono (F.filtration.le T) le_rfl
  have hmean₀ {L : Ω → ℝ} {b : ℝ}
      (h : P[L | F.filtration s] =ᵐ[P] fun ω => 1 + b * Y (min s (τ ω)) ω) :
      P[L | F.filtration s] =ᵐ[P] 1 := by
    filter_upwards [h, hY₀] with ω he h₀
    rw [he, min_eq_left (hτs ω), show Y s ω = 0 from h₀, mul_zero, add_zero]
    rfl
  have hpStart := hmean₀ (hpC s hsT)
  have hmStart := hmean₀ (b := -a) (by simpa only [neg_mul, ← sub_eq_add_neg] using hmC s hsT)
  have hpD (z : ℝ) : denominator 1 (tilt D) (Real.sqrt m) z = 1 + a * z := by
    unfold denominator a
    ring
  have hmD (z : ℝ) : denominator (-1) (tilt D) (Real.sqrt m) z = 1 - a * z := by
    unfold denominator a
    ring
  have hpBound : ∀ᵐ ω ∂P, 1 / 2 ≤ plus ω ∧ plus ω ≤ 3 / 2 := by
    filter_upwards [hpLaw, hbound] with ω hω h
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    constructor <;> linarith
  have hmBound : ∀ᵐ ω ∂P, 1 / 2 ≤ minus ω ∧ minus ω ≤ 3 / 2 := by
    filter_upwards [hmLaw, hbound] with ω hω h
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    constructor <;> linarith
  have hp₀ : ∀ᵐ ω ∂P, 0 < plus ω := hpBound.mono fun _ h =>
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1
  have hm₀ : ∀ᵐ ω ∂P, 0 < minus ω := hmBound.mono fun _ h =>
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1
  have hQp := likelihoodMeasure_isProbability hpi (ae_of_all _ hpnonneg) hpmean
  have hQm := likelihoodMeasure_isProbability hmi (ae_of_all _ hmnonneg) hmmean
  have hpLaw' : plus =ᵐ[P] fun ω => denominator 1 (tilt D) (Real.sqrt m) (Y (τ ω) ω) := by
    simpa only [hpD] using hpLaw
  have hmLaw' : minus =ᵐ[P] fun ω => denominator (-1) (tilt D) (Real.sqrt m) (Y (τ ω) ω) := by
    simpa only [hmD] using hmLaw
  have hpC' (t : ℝ) (ht : t ≤ T) : P[plus | F.filtration t] =ᵐ[P] fun ω =>
      denominator 1 (tilt D) (Real.sqrt m) (Y (min t (τ ω)) ω) := by
    simpa only [hpD] using hpC t ht
  have hmC' (t : ℝ) (ht : t ≤ T) : P[minus | F.filtration t] =ᵐ[P] fun ω =>
      denominator (-1) (tilt D) (Real.sqrt m) (Y (min t (τ ω)) ω) := by
    simpa only [hmD] using hmC t ht
  obtain ⟨kp, hkp, hkp₀, Wp, hWp⟩ := W.exists_sourceLikelihood_whiteNoise g hτ
    (fun ω => hs.trans (hτs ω)) Y hYc hYe (hs.trans hsT) hτT hp hpi hpnonneg hpmean
    hpBound hp₀ hpLaw' hpC' hb hbnd
  obtain ⟨km, hkm, hkm₀, Wm, hWm⟩ := W.exists_sourceLikelihood_whiteNoise g hτ
    (fun ω => hs.trans (hτs ω)) Y hYc hYe (hs.trans hsT) hτT hm hmi hmnonneg hmmean
    hmBound hm₀ hmLaw' hmC' hb hbnd
  letI := hQp
  letI := hQm
  refine ⟨plus, minus, hp, hm, hp₀, hm₀, hQp, hQm, kp, km, Wp, Wm, ?_, hWp, hWm,
    hpC', hmC', hMarginal, hPast, sourceSignChoice_map_shiftedNoise hp hm hp₀ hm₀ Wp Wm⟩
  intro e
  cases e
  · exact ⟨hmEnd, hmStart, hmBound, hmLaw', hkm, hkm₀⟩
  · exact ⟨hpEnd, hpStart, hpBound, hpLaw', hkp, hkp₀⟩

end SBM
