import SBM.RegularizedReplaySourceBudget
import SBM.RegularizedSelectedReplaySlot
import SBM.SelectionSignProjection

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
open SBM.SelectionSignedSourceMass SBM.SelectionSignProjection

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {F : StochasticBasis Ω P}

/-- The running conditional likelihood cancels the clipped drift
denominator on the selected interval before the shared reference
stop. The remaining reference source depends on the sign only by its
single scalar factor. -/
theorem stoppedSource_conditionalDensity_mul {η s m D : ℝ} (hm : 0 < m) (hD : 0 < D)
    (A : Set Ω) (Y : ℝ → Ω → ℝ) (G : Ω → ℝ → ℝ) (b : Ω → ℝ → ℝ) (u : Field Ω)
    (hY : ∀ ω, ContinuousOn (fun r => Y r ω) (Icc s (s + m))) (hY₀ : Y s =ᵐ[P] 0)
    (hG : ∀ ω, IntervalIntegrable (G ω) volume s (s + m))
    (L : Bool → Ω → ℝ)
    (hL : ∀ e r, r ≤ s + m → P[L e | F.filtration r] =ᵐ[P] fun ω => if ω ∈ A then
      denominator (signValue e) (tilt D) (Real.sqrt m)
        (Y (min r (sourceStopTime m s D (fun v => Y v ω) (G ω))) ω) else 1)
    (e : Bool) {r : ℝ} (hr : r ∈ Ioc s (s + m)) :
    let τ (ω : Ω) := sourceStopTime m s D (fun v => Y v ω) (G ω)
    let k := selectedReplayControl A s m (signValue e * tilt D / Real.sqrt m) b Y τ
    ∀ᵐ ω ∂P, ∀ y,
      P[L e | F.filtration r] ω * regularizedDriftSource η k u ω r y =
        signValue e * (if ω ∈ A ∧ r ≤ τ ω then
          tilt D / Real.sqrt m * b ω y * regularizedCoeff η (u ω r y) else 0) := by
  intro τ k
  have he : |signValue e| = 1 := by cases e <;> norm_num [signValue]
  filter_upwards [hL e r hr.2, hY₀] with ω hLω hYω y
  by_cases h : ω ∈ A ∧ r ≤ τ ω
  · have hstop : r ∈ Icc s (sourceStopTime m s D (fun v => Y v ω) (G ω)) := ⟨hr.1.le, h.2⟩
    have hclip := clippedTiltDrift_eq_of_sourceStop hm hD he (hY ω) hYω (hG ω) hstop
    have hcap := (sourceStopTime_caps hm hD (hY ω) hYω (hG ω) r hstop).1
    have hden := (denominator_bounds he hD (Real.sqrt_pos.mpr hm) hcap).1
    have hpos : 0 < denominator (signValue e) (tilt D) (Real.sqrt m) (Y r ω) := by linarith
    have hL' : P[L e | F.filtration r] ω = denominator (signValue e) (tilt D) (Real.sqrt m) (Y r ω) := by
      change P[L e | F.filtration r] ω = (if ω ∈ A then denominator (signValue e) (tilt D)
        (Real.sqrt m) (Y (min r (τ ω)) ω) else 1) at hLω
      simpa only [if_pos h.1, min_eq_left h.2] using hLω
    have hk : k ω r y = clippedTiltDrift (signValue e * tilt D / Real.sqrt m) (Y r ω) * b ω y :=
      if_pos ⟨h.1, hr, h.2⟩
    rw [hL', regularizedDriftSource, hk, hclip, if_pos h]
    field_simp [ne_of_gt hpos]
  · have hk : k ω r y = 0 := if_neg (fun hh => h ⟨hh.1, hh.2.2⟩)
    rw [regularizedDriftSource, hk, if_neg h]
    ring

variable [IsProbabilityMeasure P]

/-- A running conditional-density identity can be integrated over the
slot after testing against any observable already measurable at its
start. The joint integrability hypotheses justify both Fubini steps. -/
theorem integral_stoppedSource_density_cancel {s t : ℝ} (hst : s ≤ t)
    {L A : Ω → ℝ} (hL : Integrable L P) (hA : Measurable[F.filtration s] A)
    (rate ref : ℝ → Ω → ℝ)
    (hRate : ∀ r ∈ Ioc s t, Measurable[F.filtration r] (rate r))
    (hJoint : Integrable (fun z : ℝ × Ω => A z.2 * rate z.1 z.2 * L z.2)
      ((volume.restrict (Ioc s t)).prod P))
    (hRef : Integrable (fun z : ℝ × Ω => A z.2 * ref z.1 z.2)
      ((volume.restrict (Ioc s t)).prod P))
    (hCancel : ∀ r ∈ Ioc s t, (fun ω => P[L | F.filtration r] ω * rate r ω) =ᵐ[P] ref r) :
    (∫ ω, A ω * (∫ r in s..t, rate r ω) * L ω ∂P) =
      ∫ ω, A ω * (∫ r in s..t, ref r ω) ∂P := by
  let μ := (volume : Measure ℝ).restrict (Ioc s t)
  let V (z : ℝ × Ω) := A z.2 * rate z.1 z.2 * L z.2
  let R (z : ℝ × Ω) := A z.2 * ref z.1 z.2
  rw [show (∫ ω, A ω * (∫ r in s..t, rate r ω) * L ω ∂P) = ∫ ω, ∫ r, V (r, ω) ∂μ ∂P by
    simp only [V, μ, intervalIntegral.integral_of_le hst, integral_mul_const, integral_const_mul]]
  rw [show (∫ ω, A ω * (∫ r in s..t, ref r ω) ∂P) = ∫ ω, ∫ r, R (r, ω) ∂μ ∂P by
    simp only [R, μ, intervalIntegral.integral_of_le hst, integral_const_mul]]
  rw [← integral_prod_symm _ hJoint, ← integral_prod_symm _ hRef, integral_prod _ hJoint, integral_prod _ hRef]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc s t) measurableSet_Ioc,
    hJoint.prod_right_ae] with r hr hi
  have hMeas : StronglyMeasurable[F.filtration r] (fun ω => A ω * rate r ω) :=
    (((hA.mono (F.filtration.mono hr.1.le) le_rfl).mul (hRate r hr))).stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left hMeas hi hL
  rw [← integral_condExp (F.filtration.le r) (f := fun ω => A ω * rate r ω * L ω)]
  apply integral_congr_ae
  filter_upwards [hpull, hCancel r hr] with ω hω hCancelω
  change P[(fun ω => A ω * rate r ω) * L | F.filtration r] ω = A ω * ref r ω
  rw [hω]
  change A ω * rate r ω * P[L | F.filtration r] ω = A ω * ref r ω
  rw [← hCancelω]
  ring

omit [IsProbabilityMeasure P] in
/-- Testing a spatial source against a deterministic function
preserves the pointwise running-density cancellation. -/
theorem stoppedSource_density_cancel_spatialTest {r : ℝ}
    {L : Ω → ℝ} (source ref : Ω → ℝ → ℝ) (φ : ℝ → ℝ)
    (hCancel : ∀ᵐ ω ∂P, ∀ x, P[L | F.filtration r] ω * source ω x = ref ω x) :
    (fun ω => P[L | F.filtration r] ω * ∫ x, φ x * source ω x) =ᵐ[P]
      fun ω => ∫ x, φ x * ref ω x := by
  filter_upwards [hCancel] with ω hω
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [← hω]
  ring

end SBM
