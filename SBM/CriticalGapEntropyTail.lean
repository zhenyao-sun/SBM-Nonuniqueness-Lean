import SBM.CriticalGapEntropyTest
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open MeasureTheory Set Filter

namespace SBM

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Conditional Jensen for the smooth cutoff entropy, by its tangent
inequality with a bounded, past-measurable slope. -/
theorem criticalEntropyTest_condExp_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [SigmaFinite (P.trim hm)] {ν H : ℝ} (hν : 0 < ν) {X : Ω → ℝ} (hX : Integrable X P) :
    (fun ω => criticalEntropyTest ν H (P[X | m] ω)) ≤ᵐ[P]
      P[(fun ω => criticalEntropyTest ν H (X ω)) | m] := by
  let x := P[X | m]
  let S (ω : Ω) := criticalEntropySlope ν H (x ω)
  let U (ω : Ω) := criticalEntropyTest ν H (x ω)
  let D (ω : Ω) := X ω - x ω
  have hContS := continuous_iff_continuousAt.mpr
    (fun r => (hasDerivAt_criticalEntropySlope (H := H) hν r).continuousAt)
  have hContU := continuous_iff_continuousAt.mpr
    (fun r => (hasDerivAt_criticalEntropyTest (H := H) hν r).continuousAt)
  have hxm : Measurable[m] x := stronglyMeasurable_condExp.measurable
  have hSm : StronglyMeasurable[m] S := (hContS.measurable.comp hxm).stronglyMeasurable
  have hUm : StronglyMeasurable[m] U := (hContU.measurable.comp hxm).stronglyMeasurable
  have hxi : Integrable x P := integrable_condExp
  have hUi : Integrable U P := @integrable_criticalEntropyTest Ω mΩ P x ν H hν hxi
  obtain ⟨R, _, hR⟩ := criticalEntropySlope_bounded (H := H) hν
  have hDi : Integrable D P := hX.sub hxi
  have hSD : Integrable (fun ω => S ω * D ω) P :=
    hDi.bdd_mul' (hSm.aestronglyMeasurable.mono hm)
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hR (x ω)))
  have hD : P[D | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub hX hxi m, (condExp_of_stronglyMeasurable hm hxm.stronglyMeasurable hxi).eventuallyEq] with
      ω h₁ h₂
    simpa [D, x, Pi.sub_apply, h₂] using h₁
  have hProd := condExp_mul_of_stronglyMeasurable_left hSm hSD hDi
  have hI := condExp_add hUi hSD m
  have hU : P[U | m] =ᵐ[P] U := (condExp_of_stronglyMeasurable hm hUm hUi).eventuallyEq
  have hTan := condExp_mono (m := m) (hUi.add hSD) (@integrable_criticalEntropyTest Ω mΩ P X ν H hν hX)
    (ae_of_all P fun ω => criticalEntropy_tangent_le (H := H) hν (x ω) (X ω))
  filter_upwards [hProd, hD, hI, hU, hTan] with ω hp hd hi hu ht
  change P[(fun ω => S ω * D ω) | m] ω = S ω * P[D | m] ω at hp
  change P[D | m] ω = 0 at hd
  simpa only [Pi.add_apply, hi, hu, hp, hd, mul_zero, add_zero, U, x] using ht

/-- A nonnegative mean-one density has its clipped entropy bounded
at a past time by the terminal clipped entropy plus a fixed constant. -/
theorem clippedLogMoment_condExp_le [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {K : ℝ} (hK : 0 ≤ K)
    {X : Ω → ℝ} (hX : Integrable X P) (hX₀ : 0 ≤ᵐ[P] X) (hMean : (∫ ω, X ω ∂P) = 1) :
    let G (x : ℝ) := x * min K (Real.log (max 1 x))
    (∫ ω, G (P[X | m] ω) ∂P) ≤ (∫ ω, G (X ω) ∂P) + 4 := by
  intro G
  let H := Real.exp K
  have hH : 1 ≤ H := by simpa [H] using Real.exp_le_exp.mpr hK
  have hLog : Real.log H = K := Real.log_exp _
  let Y := P[X | m]
  have hYi : Integrable Y P := integrable_condExp
  have hY₀ : 0 ≤ᵐ[P] Y := condExp_nonneg hX₀
  have hG : Continuous G := by
    unfold G
    refine continuous_id.mul (continuous_const.min ?_)
    apply Continuous.log (continuous_const.max continuous_id)
    intro x
    exact (zero_lt_one.trans_le (le_max_left (1 : ℝ) x)).ne'
  have hGi (f : Ω → ℝ) (hf : Integrable f P) :
      Integrable (fun ω => G (f ω)) P := by
    apply (hf.norm.const_mul K).mono' (hG.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    filter_upwards [] with ω
    change ‖f ω * min K (Real.log (max 1 (f ω)))‖ ≤ K * ‖f ω‖
    rw [norm_mul, Real.norm_of_nonneg (le_min hK (Real.log_nonneg (le_max_left _ _))), mul_comm K]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
  have hY := (hGi Y hYi).sub (integrable_const (1 : ℝ))
  have hU (f : Ω → ℝ) (hf : Integrable f P) :
      Integrable (fun ω => criticalEntropyTest 1 H (f ω)) P :=
    @integrable_criticalEntropyTest Ω mΩ P f 1 H zero_lt_one hf
  have hLo : (∫ ω, G (Y ω) - 1 ∂P) ≤ ∫ ω, criticalEntropyTest 1 H (Y ω) ∂P := by
    apply integral_mono_ae hY (hU Y hYi)
    filter_upwards [hY₀] with ω hω
    simpa only [hLog, G] using
      clipped_log_sub_one_le_criticalEntropyTest zero_lt_one le_rfl hH hω
  have hMid : (∫ ω, criticalEntropyTest 1 H (Y ω) ∂P) ≤
      ∫ ω, criticalEntropyTest 1 H (X ω) ∂P := by
    rw [← integral_condExp hm (f := fun ω => criticalEntropyTest 1 H (X ω))]
    exact integral_mono_ae (hU Y hYi) integrable_condExp
      (criticalEntropyTest_condExp_le (mΩ := mΩ) (P := P) (H := H) hm zero_lt_one hX)
  have hHi : (∫ ω, criticalEntropyTest 1 H (X ω) ∂P) ≤
      ∫ ω, 3 * X ω + G (X ω) ∂P := by
    apply integral_mono_ae (hU X hX) ((hX.const_mul 3).add (hGi X hX))
    filter_upwards [hX₀] with ω hω
    simpa only [G, hLog, mul_add, mul_comm (X ω) 3] using
      criticalEntropyTest_le_clipped_log zero_lt_one le_rfl hH hω
  rw [integral_sub (hGi Y hYi) (integrable_const _), integral_const,
    measureReal_univ_eq_one, one_smul] at hLo
  rw [integral_add (hX.const_mul 3) (hGi X hX), integral_const_mul, hMean, mul_one] at hHi
  linarith

end SBM
