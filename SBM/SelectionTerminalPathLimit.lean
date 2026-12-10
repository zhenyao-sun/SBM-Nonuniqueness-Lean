import SBM.SelectionTerminalScreenLimit
import SBM.SelectionTerminalAtomLimit
import SBM.SelectionLimitPath

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace SBM.SelectionTerminalPathLimit

open SBM SBM.SelectionLimit SBM.SelectionTerminalAtomLimit
open SBM.SelectionPhysicalScreenPerturbation SBM.SelectionSignedScreenKernelRestart
open SBM.SelectionScreenedVariance

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- The archived approaching times are admissible in the continuous tempered path topology. -/
theorem terminal_sub_times_tendsto {t : ℝ} (ht : 0 ≤ t) {ε : ℕ → ℝ}
    (hε : ∀ n, ε n ≤ t) (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => (⟨t-ε n, sub_nonneg.mpr (hε n)⟩ : Ici (0 : ℝ))) atTop
      (𝓝 (⟨t,ht⟩ : Ici (0 : ℝ))) := by
  apply tendsto_subtype_rng.mpr
  simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub he

/-- Point-source terminal pairing along an actual nonnegative continuous tempered path. -/
theorem point_source_pairing_tendsto_tempered {v : ℝ → ℝ → ℝ} (hv : TemperedPath v)
    (hpos : ∀ t ≥ 0, ∀ x, 0 ≤ v t x) {q c : ℝ} (hq : 0 ≤ q)
    {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    {r : ℕ → Ici (0 : ℝ)} {t : Ici (0 : ℝ)} (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => ∫ y, V (ε n,y)*v (r n) y) atTop (𝓝 (q*v t c)) := by
  let P := temperedWeightedPath v hv
  have hp : Tendsto (fun n => P (r n)) atTop (𝓝 (P t)) := P.continuous.continuousAt.tendsto.comp hr
  have hd : Tendsto (fun n => q^2*kernelConstant*Real.sqrt (ε n)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp he).const_mul (q^2*kernelConstant)
  have h := heat_perturbed_pairing_tendsto_atom hε he hp c q
    (F := fun n y => V (ε n,y))
    (fun n => hV.1.comp ((measurable_const (a := ε n)).prodMk measurable_id)) hd
    (fun n y => point_source_relative_heat_error hq (hε n) hV y)
  simpa only [P,fieldValue_temperedWeightedPath v hv hpos] using h

/-- The physical derivative kernel pairs to unit point evaluation, also for
a signed killing potential with the actual inverse-square-root initial cap. -/
theorem derivative_pairing_tendsto_tempered (L : PhysicalBridgeDrivingLaw ν)
    {U : ℝ × ℝ → ℝ} (hU : Measurable U) {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ s > 0, ∀ y, |U (s,y)| ≤ B*(Real.sqrt s)⁻¹)
    {v : ℝ → ℝ → ℝ} (hv : TemperedPath v) (hpos : ∀ t ≥ 0, ∀ x, 0 ≤ v t x)
    (c : ℝ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    {r : ℕ → Ici (0 : ℝ)} {t : Ici (0 : ℝ)} (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => ∫ y, finitePointSourceKilledHeatKernel U 0 (ε n) c y * v (r n) y)
      atTop (𝓝 (v t c)) := by
  let P := temperedWeightedPath v hv
  have hp : Tendsto (fun n => P (r n)) atTop (𝓝 (P t)) := P.continuous.continuousAt.tendsto.comp hr
  have hm (n : ℕ) : Measurable (fun y => finitePointSourceKilledHeatKernel U 0 (ε n) c y) := by
    have h := SelectionFiniteKernelComparison.measurable_kernelOn L hU hcap
      (measurable_const (a := (0:ℝ))) (measurable_const (a := ε n))
      (measurable_const (a := c)) measurable_id
    simpa only [SelectionFiniteKernelComparison.kernelOn_eq le_rfl (hε n)] using h
  have hd : Tendsto (fun n => Real.exp (2*B*Real.sqrt (ε n))-1) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.continuousAt.tendsto.comp he).const_mul (2*B)
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp hs).sub_const 1
  have h := heat_perturbed_pairing_tendsto_atom hε he hp c 1 hm hd
    (fun n y => by
      simpa only [one_mul] using (signed_zero_kernel_heat_error L hU hB (hε n) hcap c y))
  simpa only [P,fieldValue_temperedWeightedPath v hv hpos,one_mul] using h

/-- The standard derivative kernel uses the actual nonnegative point potential. -/
theorem standard_derivative_pairing_tendsto_tempered (L : PhysicalBridgeDrivingLaw ν)
    {q c : ℝ} (hq : 0 ≤ q) {V : ℝ × ℝ → ℝ} (hV : IsPointSourceLimit q c V)
    {v : ℝ → ℝ → ℝ} (hv : TemperedPath v) (hpos : ∀ t ≥ 0, ∀ x, 0 ≤ v t x)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    {r : ℕ → Ici (0 : ℝ)} {t : Ici (0 : ℝ)} (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => ∫ y, finitePointSourceKilledHeatKernel V 0 (ε n) c y * v (r n) y)
      atTop (𝓝 (v t c)) :=
  derivative_pairing_tendsto_tempered L hV.1 (by unfold kernelConstant; positivity)
    (fun _ hs y => point_source_invSqrt_envelope hq hV hs y) hv hpos c hε he hr

/-- The signed derivative kernel uses the actual difference of the point
potential and its nonnegative screen perturbation. -/
theorem signed_derivative_pairing_tendsto_tempered (L : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 ≤ tilt) (hA : 0 ≤ A) {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    {v : ℝ → ℝ → ℝ} (hv : TemperedPath v) (hpos : ∀ t ≥ 0, ∀ x, 0 ≤ v t x)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    {r : ℕ → Ici (0 : ℝ)} {t : Ici (0 : ℝ)} (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => ∫ y, finitePointSourceKilledHeatKernel (V-H) 0 (ε n) c y * v (r n) y)
      atTop (𝓝 (v t c)) :=
  derivative_pairing_tendsto_tempered L (hV.1.sub hH.measurable)
    (by unfold kernelConstant; positivity)
    (fun _ hs y => signed_screen_potential_cap hq ha hζ htilt hA hV hH hs y)
    hv hpos c hε he hr

open SBM.SelectionScreenInitialEnvelope SBM.SelectionTerminalScreenLimit

/-- The single Gaussian screen paired against the actual moving tempered path. -/
theorem gaussian_screen_pairing_tendsto_tempered (L : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A b : ℝ} (hq : 0 < q) (ha : 0 < a) (ha₁ : a ≤ 1) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hb : 0 < b) {V H : ℝ × ℝ → ℝ}
    (hV : IsPointSourceLimit q c V)
    (hH : IsPhysicalScreenPerturbation V H (gaussianTest b a c) a ζ c tilt A)
    {v : ℝ → ℝ → ℝ} (hv : TemperedPath v) (hpos : ∀ t ≥ 0, ∀ x, 0 ≤ v t x)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    {r : ℕ → Ici (0 : ℝ)} {t : Ici (0 : ℝ)} (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => ∫ y, H (ε n,y)*v (r n) y) atTop
      (𝓝 (∫ y, (tilt*gaussianTest b a c y)*v t y)) := by
  let P := temperedWeightedPath v hv
  have hp : Tendsto (fun n => P (r n)) atTop (𝓝 (P t)) := P.continuous.continuousAt.tendsto.comp hr
  have h := physical_gaussian_screen_pairing_tendsto L hq ha ha₁ hζ htilt hA hb hV hH hε he hp
  simpa only [P,fieldValue_temperedWeightedPath v hv hpos] using h

/-- The dyadic prefix screen paired against the actual moving tempered path. -/
theorem prefix_screen_pairing_tendsto_tempered (L : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A b : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hb : 0 < b) (k : ℕ) {V H : ℝ × ℝ → ℝ}
    (hV : IsPointSourceLimit q c V)
    (hH : IsPhysicalScreenPerturbation V H (prefixTest b k c) a ζ c tilt A)
    {v : ℝ → ℝ → ℝ} (hv : TemperedPath v) (hpos : ∀ t ≥ 0, ∀ x, 0 ≤ v t x)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    {r : ℕ → Ici (0 : ℝ)} {t : Ici (0 : ℝ)} (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => ∫ y, H (ε n,y)*v (r n) y) atTop
      (𝓝 (∫ y, (tilt*prefixTest b k c y)*v t y)) := by
  let P := temperedWeightedPath v hv
  have hp : Tendsto (fun n => P (r n)) atTop (𝓝 (P t)) := P.continuous.continuousAt.tendsto.comp hr
  have h := physical_prefix_screen_pairing_tendsto L hq ha hζ htilt hA hb k hV hH hε he hp
  simpa only [P,fieldValue_temperedWeightedPath v hv hpos] using h

/-- The exact signed potential pairing converges to the point atom
minus the screen. The Bochner integral splits on a short terminal interval
because both physical summands are integrable there. -/
theorem signed_potential_pairing_tendsto_tempered (L : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A b B : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 ≤ B)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Continuous G) (hG₀ : ∀ y, 0 ≤ G y)
    (hGb : ∀ y, G y ≤ B * Real.exp (-b*(y-c)^2))
    {v : ℝ → ℝ → ℝ} (hv : TemperedPath v) (hpos : ∀ t ≥ 0, ∀ x, 0 ≤ v t x)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    {r : ℕ → Ici (0 : ℝ)} {t : Ici (0 : ℝ)} (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => ∫ y, (V-H) (ε n,y)*v (r n) y) atTop
      (𝓝 (q*v t c - ∫ y, (tilt*G y)*v t y)) := by
  let P := temperedWeightedPath v hv
  have hp : Tendsto (fun n => P (r n)) atTop (𝓝 (P t)) := P.continuous.continuousAt.tendsto.comp hr
  have h := physical_screen_pairing_tendsto L hq ha hζ htilt hA hb hB hV hH hG hG₀ hGb hε he hp
  have hHlim : Tendsto (fun n => ∫ y, H (ε n,y)*v (r n) y) atTop
      (𝓝 (∫ y, (tilt*G y)*v t y)) := by
    simpa only [P,fieldValue_temperedWeightedPath v hv hpos] using h
  have hm : Tendsto (fun n => A*tilt*a⁻¹*ε n) atTop (𝓝 0) := by simpa using he.const_mul _
  refine ((point_source_pairing_tendsto_tempered hv hpos hq.le hV hε he hr).sub hHlim).congr' ?_
  filter_upwards [he.eventually_lt_const zero_lt_one,hm.eventually_lt_const zero_lt_one] with n hn hs
  have hiH : Integrable (fun y => H (ε n,y)*v (r n) y) := by
    simpa only [P,fieldValue_temperedWeightedPath v hv hpos] using
      physical_screen_pairing_integrable_short hq ha hζ htilt.le hA hb hB hV hH
        hG.measurable hG₀ hGb (hε n) hn.le hs.le (P (r n))
  have hi := (SBM.SelectionTwoTimeLaplace.integrable_heatKernel_fieldValue (P (r n)) (hε n) c).const_mul q
  have hiV : Integrable (fun y => V (ε n,y)*v (r n) y) := by
    have hVmeas : Measurable (fun y => V (ε n,y)*fieldValue (P (r n)) y) :=
      (hV.1.comp ((measurable_const (a := ε n)).prodMk measurable_id)).mul
        (continuous_fieldValue.comp (continuous_const.prodMk continuous_id)).measurable
    have hVint := hi.mono' hVmeas.aestronglyMeasurable (ae_of_all _ fun y => by
      obtain ⟨hnn, hle⟩ := hV.2.1 (ε n) (hε n) y
      rw [Real.norm_of_nonneg (mul_nonneg hnn (fieldValue_nonneg _ _))]
      have heq : heatKernel (ε n) (y-c) = heatKernel (ε n) (c-y) := by
        rw [← heatKernel_neg (ε n) (c-y),neg_sub]
      rw [heq] at hle
      exact (mul_le_mul_of_nonneg_right hle (fieldValue_nonneg _ _)).trans_eq (by ring))
    simpa only [P,fieldValue_temperedWeightedPath v hv hpos] using hVint
  simp only [Pi.sub_apply,sub_mul,integral_sub hiV hiH]

omit [IsProbabilityMeasure ν] in
/-- Fatou passes a uniform exponential-test upper bound to the actual terminal
pairings whenever the two real pairings converge almost surely. -/
theorem terminal_exponential_fatou {D J : ℕ → Ω → ℝ} {d j : Ω → ℝ}
    {m : ℝ} {C : ℝ≥0∞}
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun n => D n ω) atTop (𝓝 (d ω)) ∧
      Tendsto (fun n => J n ω) atTop (𝓝 (j ω)))
    (hm : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (m*D n ω*Real.exp (-J n ω))) ν)
    (hC : ∀ᶠ n in atTop, (∫⁻ ω, ENNReal.ofReal (m*D n ω*Real.exp (-J n ω)) ∂ν) ≤ C) :
    (∫⁻ ω, ENNReal.ofReal (m*d ω*Real.exp (-j ω)) ∂ν) ≤ C := by
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal (m*D n ω*Real.exp (-J n ω))
  calc
    _ = ∫⁻ ω, liminf (fun n => F n ω) atTop ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with ω hω
      have h : Tendsto (fun n => F n ω) atTop (𝓝
          (ENNReal.ofReal (m*d ω*Real.exp (-j ω)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hω.1.const_mul m).mul
          (Real.continuous_exp.continuousAt.tendsto.comp hω.2.neg))
      exact h.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, F n ω ∂ν) atTop := lintegral_liminf_le' hm
    _ ≤ C := liminf_le_of_frequently_le' hC.frequently

end SBM.SelectionTerminalPathLimit
