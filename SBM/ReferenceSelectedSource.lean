import SBM.SelectedSourceCoordinate
import SBM.RandomSourceReplay

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Classical
open SBM.SelectionSignedSourceMass SBM.SelectionSourceBudget

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 900000 in
/-- Build the stopped pair of likelihoods directly from the reference
field, a bounded start-measurable proposal center and the selection
event in the start-time sigma algebra. Both signs share one stop. -/
theorem WhiteNoise.exists_referenceSelectedSource (W : WhiteNoise F)
    {η s m D R Rw RX : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (hm : 0 < m) (hD : 0 < D)
    {A : Set Ω} (hA : MeasurableSet[F.filtration s] A)
    {X : Ω → ℝ} (hX : Measurable[F.filtration s] X) (hXb : ∀ ω, |X ω| ≤ RX)
    {w : ℝ → ℝ} {Lw : ℝ≥0} (hL : LipschitzWith Lw w) (hR : 0 ≤ R)
    (hw₀ : ∀ y, R < |y| → w y = 0) (hunit : (∫ y, w y ^ 2) = 1)
    (hRw : 0 ≤ Rw) (hwb : ∀ y, |w y| ≤ Rw)
    (u : Field Ω) (hu : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    {M : ℝ} (hU : ∀ p : SpaceTime, p.1 ≤ s + m →
      Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧ (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M) :
    ∃ (Y : ℝ → Ω → ℝ) (G : Ω → ℝ → ℝ) (L : Bool → Ω → ℝ) (k : Bool → PredictableL2 F)
      (hLm : ∀ e, Measurable[F.filtration (s + m)] (L e))
      (hLb : ∀ e, ∀ᵐ ω ∂P, L e ω ∈ Icc (1 / 2 : ℝ) (3 / 2)),
      let τ (ω : Ω) := sourceStopTime m s D (fun t => Y t ω) (G ω)
      (∀ᵐ ω ∂P, ∀ r, G ω r = ∫ y, sourceBump m (X ω) w y * regularizedCoeff η (u ω r y)) ∧
      IsStoppingTime F.filtration τ ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧
      (∀ t ≥ 0, Measurable[F.filtration t] (Y t)) ∧
      (∀ t, Y t =ᵐ[P] W.walshProcess
        (PredictableL2.ofStartMeasurableBump hs (le_add_of_nonneg_right hm.le) hm hX
          hL.continuous.measurable hunit) t) ∧
      Y s =ᵐ[P] 0 ∧
      (∀ ω, IntervalIntegrable (G ω) volume s (s + m)) ∧
      (∀ e, P[L e | F.filtration s] =ᵐ[P] 1) ∧
      (∀ e r, r ≤ s + m → P[L e | F.filtration r] =ᵐ[P] fun ω => if ω ∈ A then
        denominator (if e then 1 else -1) (tilt D) (Real.sqrt m) (Y (min r (τ ω)) ω) else 1) ∧
      (∀ᵐ ω ∂P, L true ω + L false ω = 2) ∧
      (∀ e z, z.2.1 ∉ Ioc s (s + m) → (k e).val z = 0) ∧
      (∀ e, ∀ᵐ ω ∂P, ω ∉ A → ∀ᵐ p ∂intensity, (k e).val (ω, p) = 0) ∧
      (∀ e r, r ∈ Ioc s (s + m) → ∀ᵐ ω ∂P, ∀ y, (k e).val (ω, r, y) =
        if ω ∈ A ∧ r ≤ τ ω then
          clippedTiltDrift ((if e then 1 else -1) * tilt D / Real.sqrt m) (Y r ω) *
            sourceBump m (X ω) w y else 0) ∧
      ∀ e, ∃ C ≥ 0, (∀ᵐ ω ∂P, (∫ p, (k e).val (ω, p) ^ 2 ∂intensity) ≤ C ^ 2) ∧
        ∃ W' : WhiteNoise (F.ofLikelihood ((hLm e).mono (F.filtration.le _) le_rfl)
          ((hLb e).mono fun _ h => (by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1)),
          ∀ r, W'.value r =ᵐ[P] W.shiftedWalshValue (k e) r.predictableIndicator := by
  let T := s + m
  have hsT : s ≤ T := le_add_of_nonneg_right hm.le
  let b (ω : Ω) := sourceBump m (X ω) w
  have hbm : Measurable[(F.filtration s).prod inferInstance] (uncurry b) := by
    letI : MeasurableSpace Ω := F.filtration s
    change Measurable (fun z : Ω × ℝ =>
      m ^ (-(1 / 4 : ℝ)) * w ((z.2 - X z.1) / Real.sqrt m))
    exact (hL.continuous.measurable.comp ((measurable_snd.sub (hX.comp measurable_fst)).div_const _)).const_mul _
  obtain ⟨E, hEm, hEi, hE, hEnv⟩ := exists_randomCenter_bump_envelope hm hXb hw₀ hRw hwb
  obtain ⟨G, hG, hGm, hGi⟩ := F.exists_randomWeight_occupationRate hs hsT u hu hU hη hbm hEi hEnv
  obtain ⟨Y, hYm, hYc, hY₀, hYe, _⟩ :=
    W.exists_startMeasurable_bumpBrownian hs hsT hm hR hX hL hw₀ hunit
  let g := PredictableL2.ofStartMeasurableBump hs hsT hm hX hL.continuous.measurable hunit
  let τ (ω : Ω) := sourceStopTime m s D (fun t => Y t ω) (G ω)
  have hτ : IsStoppingTime F.filtration τ :=
    isStoppingTime_sourceStopTime F.filtration hm (fun t ht => hYm t (hs.trans ht.1))
      (fun ω => (hYc ω).continuousOn) hGm hGi
  have hτs (ω : Ω) : τ ω ∈ Icc s T := (clampedFirstHit_spec hsT (fun _ h => h.1)).1
  have hcap : ∀ᵐ ω ∂P, |(tilt D / Real.sqrt m) * Y (τ ω) ω| ≤ 1 / 2 := by
    filter_upwards [hY₀] with ω h₀
    have hcap := (sourceStopTime_caps hm hD (hYc ω).continuousOn
      (show Y s ω = 0 from h₀) (hGi ω) (τ ω) ⟨(hτs ω).1, le_rfl⟩).1
    obtain ⟨hl, hu⟩ := denominator_bounds (e := 1) (by norm_num) hD (Real.sqrt_pos.mpr hm) hcap
    have he : denominator 1 (tilt D) (Real.sqrt m) (Y (τ ω) ω) =
        1 + (tilt D / Real.sqrt m) * Y (τ ω) ω := by unfold denominator; ring
    rw [he] at hl hu
    rw [abs_le]
    constructor <;> linarith
  have hbnd (ω : Ω) (r : ℝ) (_ : r ∈ Ioc (0 : ℝ) T) (y : ℝ) :
      |g.val (ω, r, y)| ≤ |E y| := by
    change |spatialWeightIntegrand (b ω) s T (r, y)| ≤ |E y|
    by_cases h : r ∈ Ioc s T
    · simpa only [spatialWeightIntegrand, indicator_of_mem h] using hEnv ω y
    · rw [spatialWeightIntegrand, indicator_of_notMem h, abs_zero]
      exact abs_nonneg _
  have hpre (z : Ω × SpaceTime) (hz : z.2.1 ≤ s) : g.val z = 0 := by
    change spatialWeightIntegrand (b z.1) s T z.2 = 0
    rw [spatialWeightIntegrand, indicator_of_notMem (show z.2.1 ∉ Ioc s T from fun hr => hz.not_gt hr.1)]
  obtain ⟨L, k, hLm, hLb, hStart, hCancel, hSupp, hReject, _, hCond, hFormula, hLocal⟩ :=
    W.exists_selectedSource_shifted_whiteNoise g hs hsT hA hpre Y hYc hYe hτ
      (fun ω => (hτs ω).1) (fun ω => (hτs ω).2) hY₀ hcap hEm hE hbnd
  refine ⟨Y, G, L, k, hLm, hLb, hG, hτ, hYc, hYm, hYe, hY₀, hGi,
    hStart, hCond, hCancel, hSupp, hReject, ?_, hLocal⟩
  intro e r hr
  filter_upwards [hFormula e r hr] with ω he y
  rw [he y]
  have hfit : g.val (ω, r, y) = sourceBump m (X ω) w y := by
    change spatialWeightIntegrand (b ω) s T (r, y) = b ω y
    rw [spatialWeightIntegrand, indicator_of_mem hr]
  rw [hfit]

end SBM
