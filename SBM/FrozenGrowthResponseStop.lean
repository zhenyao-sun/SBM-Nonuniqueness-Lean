import SBM.FrozenGrowthStopping
import SBM.FrozenInitialConditioning
import SBM.FrozenConditionalDensityDowncrossing

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SBM

/-- The growth stop gives all tested rates a common strictly positive
density cutoff. Its survival failure is controlled under selected
size bias by the stronger growth envelope. -/
theorem exists_selected_growth_response_stop
    {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    (F : Filtration ℝ mΩ) {a T m c c' q : ℝ}
    (haT : a ≤ T) (hm : 0 < m) (hc : 0 < c) (hcc' : c < c') (hq : 0 ≤ q)
    (M D : ℝ → Ω → ℝ) (d : Ω → ℝ) {E : Set Ω} (hE : MeasurableSet[F a] E)
    (hMm : ∀ r ∈ Icc a T, Measurable[F r] (M r))
    (hMc : ∀ ω, ContinuousOn (M · ω) (Icc a T))
    (hInit : ∀ ω ∈ E, c * m ^ q ≤ M a ω)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hd : ∀ ω, d ω ≠ 0 → ω ∈ E ∧ d₀ ≤ d ω)
    (hD : ∀ ω ∈ E, ∀ r ∈ Icc a T, D r ω = d ω * M r ω) :
    ∃ τ : Ω → ℝ, IsStoppingTime F τ ∧ (∀ ω, τ ω ∈ Icc a T) ∧
      (∀ ω ∈ E, ∀ r ∈ Icc a (τ ω), c * (m + (r - a)) ^ q ≤ M r ω) ∧
      (∀ ω r, d ω ≠ 0 → r ∈ Icc a (τ ω) → d₀ * (c * m ^ q) ≤ D r ω) ∧
      (Q {ω | τ ω < T} ≤ Q {ω | ∃ r ∈ Icc a T, M r ω < c' * (m + (r - a)) ^ q}) ∧
      (∀ ω ∈ E, ∀ t ∈ Ico a T, t < τ ω ↔ ∀ r ∈ Icc a t, c * (m+(r-a))^q < M r ω) := by
  obtain ⟨τ, hτ, hτI, hFloor, hHit, hSurv⟩ := exists_selected_moving_mass_stop F haT hm hMm hMc hE hInit
  refine ⟨τ, hτ, hτI, hFloor, ?_, moving_mass_stop_bad_le hm hcc' M τ hτI
    (fun ω hw => (hHit ω hw).2), hSurv⟩
  intro ω r hdω hr
  obtain ⟨hω, hωd⟩ := hd ω hdω
  have he : r ∈ Icc a T := ⟨hr.1, hr.2.trans (hτI ω).2⟩
  have hpow : m ^ q ≤ (m + (r - a)) ^ q :=
    Real.rpow_le_rpow hm.le (by linarith [hr.1]) hq
  rw [hD ω hω r he]
  exact mul_le_mul hωd ((mul_le_mul_of_nonneg_left hpow hc.le).trans (hFloor ω hω r hr))
    (by positivity) (hd₀.le.trans hωd)

/-- A surviving gap above the moving floor is rare under the original
selected law. The reciprocal start bound enters only through the
pointwise comparison with the mean-one density. -/
theorem selected_survival_reference_probability_le
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration ℝ mΩ) {D : ℝ → Ω → ℝ} (hD : Martingale D F P)
    {a t : ℝ} (hat : a ≤ t) (hD₀ : ∀ ω, 0 ≤ D t ω)
    (hDa : D a =ᵐ[P] fun _ => 1)
    {E G : Set Ω} (hE : MeasurableSet[F a] E) (hEP : P E ≠ 0) (hG : MeasurableSet G)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 < L)
    (hFloor : ∀ᵐ ω ∂P[|E], ω ∈ G → L ≤ K * D t ω) :
    (P[|E]).real G ≤ K / L := by
  let P₀ := P[|E]
  haveI : IsProbabilityMeasure P₀ := cond_isProbabilityMeasure hEP
  have hM := hD.setIntegral_eq hat hE
  have hDsum : (∫ ω, D t ω ∂P₀) = 1 := by
    have hP : 0 < P.real E := ENNReal.toReal_pos hEP (measure_ne_top P _)
    have he : (∫ ω in E, D t ω ∂P) = P.real E := by
      rw [← hM, integral_congr_ae (ae_restrict_of_ae hDa), setIntegral_const, smul_eq_mul, mul_one]
    change (∫ ω, D t ω ∂((P E)⁻¹ • P.restrict E)) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, he, ← measureReal_def,
      inv_mul_cancel₀ hP.ne']
  have hBound : (∫ ω, G.indicator (fun _ => L) ω ∂P₀) ≤ ∫ ω, K * D t ω ∂P₀ := by
    apply integral_mono_ae ((integrable_const L).indicator hG)
      ((integrable_cond_initial_event hEP (hD.integrable t)).const_mul K)
    filter_upwards [hFloor] with ω hω
    by_cases hw : ω ∈ G
    · simpa only [indicator_of_mem hw] using hω hw
    · simpa only [indicator_of_notMem hw] using mul_nonneg hK (hD₀ ω)
  rw [integral_indicator hG, setIntegral_const, smul_eq_mul, integral_const_mul, hDsum, mul_one] at hBound
  exact (le_div_iff₀ hL).mpr hBound

end SBM
