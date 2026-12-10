import SBM.SelectionBackwardInitialRestriction
import SBM.SelectionTerminalPathLimit

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SBM.SelectionSignedScreenBackwardBridge

open SBM SBM.SelectionBackwardLocalization SBM.SelectionTerminalPathLimit
open SBM.SelectionPhysicalScreenPerturbation

variable {Ω Ξ : Type} [m₀ : MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {P : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
variable {F : Filtration ℝ m₀}

omit [IsProbabilityMeasure ν] in
/-- Deterministic initial spatial pairings give the exact exponential-test
normalization on the probability space. -/
theorem initial_product_lintegral_of_pairings {T x y : ℝ} (p : BackwardPair P F T)
    (h : ∀ᵐ ω ∂P, p.X 0 ω = x ∧ p.Y 0 ω = y) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-p.X 0 ω)*p.Y 0 ω) ∂P) =
      ENNReal.ofReal (Real.exp (-x)*y) := by
  have heq (ω : Ω) (hw : p.X 0 ω = x ∧ p.Y 0 ω = y) :
      ENNReal.ofReal (Real.exp (-p.X 0 ω)*p.Y 0 ω) = ENNReal.ofReal (Real.exp (-x)*y) := by
    rw [hw.1,hw.2]
  exact (lintegral_congr_ae (h.mono heq)).trans (by simp)

/-- The terminal signed-screen moment from the exact positive-lag backward
pairs. The starting estimate is the ordinary exponential-test pairing
at time zero. The almost-sure terminal passage uses only tempered-path
continuity and the actual physical kernels. -/
theorem signed_screen_moment_of_backward_pairs (L : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A b B m t C : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 ≤ B)
    (hm : 0 ≤ m) (ht : 0 ≤ t)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Continuous G) (hG₀ : ∀ y, 0 ≤ G y)
    (hGb : ∀ y, G y ≤ B*Real.exp (-b*(y-c)^2))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεt : ∀ n, ε n ≤ t)
    (he : Tendsto ε atTop (𝓝 0))
    {Fs : ℕ → Filtration ℝ m₀} (p : ∀ n, BackwardPair P (Fs n) (t-ε n))
    {U : Ω → ℝ → ℝ → ℝ}
    (hPath : ∀ᵐ ω ∂P, TemperedPath (U ω) ∧ ∀ s ≥ 0, ∀ x, 0 ≤ U ω s x)
    (hEnd : ∀ n, ∀ᵐ ω ∂P,
      (p n).X (t-ε n) ω = (∫ y, (V-H) (ε n,y)*U ω (t-ε n) y) ∧
      (p n).Y (t-ε n) ω = ∫ y, finitePointSourceKilledHeatKernel (V-H) 0 (ε n) c y *
        U ω (t-ε n) y)
    (hY : ∀ n, ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 (t-ε n), 0 ≤ (p n).Y s ω)
    (hInitial : ∀ n, (∫⁻ ω, ENNReal.ofReal (Real.exp (-(p n).X 0 ω)*(p n).Y 0 ω) ∂P) ≤
      ENNReal.ofReal C) :
    Integrable (fun ω => m*U ω t c*Real.exp (-(q*U ω t c-∫ y, (tilt*G y)*U ω t y))) P ∧
    (∫⁻ ω, ENNReal.ofReal (m*U ω t c*Real.exp (-(q*U ω t c-∫ y, (tilt*G y)*U ω t y))) ∂P)
      ≤ ENNReal.ofReal (m*C) := by
  let D (n : ℕ) (ω : Ω) := (p n).Y (t-ε n) ω
  let J (n : ℕ) (ω : Ω) := (p n).X (t-ε n) ω
  let d (ω : Ω) := U ω t c
  let j (ω : Ω) := q*U ω t c-∫ y, (tilt*G y)*U ω t y
  let R (ω : Ω) := m*d ω*Real.exp (-j ω)
  let Rn (n : ℕ) (ω : Ω) := m*D n ω*Real.exp (-J n ω)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 (d ω)) ∧
      Tendsto (fun n => J n ω) atTop (𝓝 (j ω)) := by
    filter_upwards [hPath,ae_all_iff.mpr hEnd] with ω hω hend
    have hr := terminal_sub_times_tendsto ht hεt he
    have hD := signed_derivative_pairing_tendsto_tempered L hq ha hζ htilt.le hA hV hH
      hω.1 hω.2 hε he hr
    have hJ := signed_potential_pairing_tendsto_tempered L hq ha hζ htilt hA hb hB hV hH
      hG hG₀ hGb hω.1 hω.2 hε he hr
    refine ⟨hD.congr' (Eventually.of_forall fun n => ?_),hJ.congr' (Eventually.of_forall fun n => ?_)⟩
    · exact (hend n).2.symm
    · exact (hend n).1.symm
  have hM (n : ℕ) : Measurable (Rn n) := by
    have hD : Measurable (D n) := (((p n).Y_adapted _).mono ((Fs n).le _)).measurable
    have hJ : Measurable (J n) := (((p n).X_adapted _).mono ((Fs n).le _)).measurable
    exact (hD.const_mul m).mul (Real.continuous_exp.measurable.comp hJ.neg)
  have hRn : ∀ᵐ ω ∂P, Tendsto (fun n => Rn n ω) atTop (𝓝 (R ω)) := hlim.mono fun ω h =>
    (h.1.const_mul m).mul (Real.continuous_exp.continuousAt.tendsto.comp h.2.neg)
  have hRm : AEStronglyMeasurable R P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hM n).aestronglyMeasurable) hRn
  have hR₀ : 0 ≤ᵐ[P] R := hPath.mono fun ω h => mul_nonneg
    (mul_nonneg hm (h.2 t ht c)) (Real.exp_pos _).le
  have hbound : (∫⁻ ω, ENNReal.ofReal (R ω) ∂P) ≤ ENNReal.ofReal (m*C) := by
    refine terminal_exponential_fatou hlim (fun n => (hM n).ennreal_ofReal.aemeasurable)
      (Eventually.of_forall fun n => ?_)
    have hp := (p n).terminal_signed_product_lintegral_le (sub_nonneg.mpr (hεt n)) (hY n)
    calc
      _ = ENNReal.ofReal m * ∫⁻ ω, ENNReal.ofReal (Real.exp (-J n ω)*D n ω) ∂P := by
        simp_rw [show ∀ ω, m*D n ω*Real.exp (-J n ω) = m*(Real.exp (-J n ω)*D n ω)
          from fun ω => by ring,ENNReal.ofReal_mul hm]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal m * ENNReal.ofReal C :=
        mul_le_mul_left' (hp.trans (hInitial n)) _
      _ = _ := (ENNReal.ofReal_mul hm).symm
  exact ⟨⟨hRm,(hasFiniteIntegral_iff_ofReal hR₀).2 (hbound.trans_lt ENNReal.ofReal_lt_top)⟩,hbound⟩

end SBM.SelectionSignedScreenBackwardBridge
