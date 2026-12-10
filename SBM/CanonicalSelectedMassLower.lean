import SBM.CanonicalSelectedOccupationMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionSignedSourceMass

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {W : WhiteNoise F} {μ : Measure Base} [IsProbabilityMeasure μ]
variable {η m D : ℝ} {u : Field Ω} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

set_option maxHeartbeats 2300000 in
/-- The actual forced replay has the signed mass lower bound on the
selected event, from the normalized occupation moments of the
unforced reference field. -/
theorem RegularizedCanonicalSlotAlignment.forced_signed_source_mass_lower
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (hm : 0 < m) (hD : 0 < D) (i : Fin n) (b : Bool)
    (hSelect : ∀ e, MeasurableSet (select e i))
    (hA : ∀ j, MeasurableSet[F.filtration (sourceGridClock m j)] (A j))
    (hAP : P (A i) ≠ 0)
    (hX : ∀ j, Measurable[F.filtration (sourceGridClock m j)] (X j))
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) (hunit : (∫ y, w y ^ 2) = 1)
    (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {G : StochasticBasis Base μ}
    (hField : ∀ e, Measurable[G.predictable] (fun z : Base × SpaceTime => field e z.1 z.2.1 z.2.2))
    (hControl : ∀ e, Measurable[G.predictable] (fun z : Base × SpaceTime => control e z.1 z.2.1 z.2.2)) :
    let s := sourceGridClock m i
    let ν := volume.restrict (Ioc s (s + m))
    let R := regularizedDriftSource η (J.referenceControl i b) u
    let β := J.occupation i
    let Q := P[|A i]
    let gate := {z : Signs n × Base | z.2 ∈ select (forceSign z.1 i b) i}
    ∀ {c K : ℝ},
      Integrable (fun z : Ω × ℝ => ∫ x, R z.1 z.2 x) (P.prod ν) →
      Integrable (Function.uncurry β) (P.prod ν) →
      MemLp (fun ω => normalizedMass m s (β ω)) 2 Q →
      c ≤ (∫ ω, normalizedMass m s (β ω) ∂Q) →
      (∫ ω, normalizedMass m s (β ω) ^ 2 ∂Q) ≤ K →
      2 * (Real.sqrt K * Real.sqrt (1 + K)) ≤ c * D →
      (tilt D * (c / 2)) * m * P.real (A i) ≤ signValue b *
        ∫ z in gate, (∫ r in s..s + m, ∫ x,
          regularizedDriftSource η (control (forceSign z.1 i b)) (field (forceSign z.1 i b)) z.2 r x)
            ∂(fairSigns n).prod μ := by
  intro s ν R β Q gate c K hR hβ hLp hMean hSq hLarge
  let τ (ω : Ω) := sourceStopTime m s D (fun t => J.coordinate i t ω) (β ω)
  let M (ω : Ω) := ∫ r in s..s + m, stoppedRate β τ ω r
  have hβQ := integrable_cond_initial_event_prod ν hAP hβ
  have hStop := (J.selected_stopped_occupation_lower hm hD i (hA i) hAP hw₀
    hβQ hLp hMean hSq hLarge).2
  have hRead := J.forced_selected_source_integral hm i b hSelect hA hX hw hunit hu
    hField hControl (φ := fun _ => 1) measurable_const
  simp only [one_mul] at hRead
  have hCancel := J.selected_source_integral_cancel hm hD i b (hA i) (hX i)
    hw hunit hu hR hβ
  change _ ≤ signValue b * _
  rw [hRead, hCancel]
  have ha : P.real (A i) ≠ 0 := (ENNReal.toReal_pos hAP (measure_ne_top _ _)).ne'
  have hNorm : ∫ ω in A i, M ω ∂P = P.real (A i) * ∫ ω, M ω ∂Q := by
    change _ = _ * ∫ ω, M ω ∂((P (A i))⁻¹ • P.restrict (A i))
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change _ = P.real (A i) * ((P.real (A i))⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hb : signValue b * signValue b = 1 := by cases b <;> norm_num [signValue]
  have hCoeff : 0 ≤ tilt D / Real.sqrt m := by unfold tilt; positivity
  change _ ≤ signValue b * ((signValue b * (tilt D / Real.sqrt m)) * ∫ ω in A i, M ω ∂P)
  rw [hNorm]
  have hAlg : signValue b * (signValue b * (tilt D / Real.sqrt m) *
      (P.real (A i) * ∫ ω, M ω ∂Q)) =
        (tilt D / Real.sqrt m) * (P.real (A i) * ∫ ω, M ω ∂Q) := by
    calc
      _ = (signValue b * signValue b) *
          ((tilt D / Real.sqrt m) * (P.real (A i) * ∫ ω, M ω ∂Q)) := by ring
      _ = _ := by rw [hb, one_mul]
  rw [hAlg]
  have hSel : 0 ≤ P.real (A i) := measureReal_nonneg
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hStop hSel) hCoeff
  convert h using 1
  field_simp [(Real.sqrt_pos.mpr hm).ne']

end SBM
