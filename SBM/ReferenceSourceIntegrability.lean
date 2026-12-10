import SBM.RegularizedSourceIntegrability
import SBM.RegularizedSelectedReplaySlot
import SBM.RegularizedSourceTransport

open MeasureTheory Set Filter
open Function

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The actual selected multiplier has compact support and a uniform
bound from clipping. This gives joint and pathwise source integrability
using only the reference field's second moments. -/
theorem integrable_regularizedSelectedSource {η s m a A B M : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s)
    (event : Set Ω) (w : Ω → ℝ → ℝ) (C : ℝ → Ω → ℝ) (τ : Ω → ℝ)
    (hB : 0 ≤ B) (hW : ∀ ω x, |w ω x| ≤ B) (hSupp : ∀ ω x, x ∉ Icc (-A) A → w ω x = 0)
    (u : Field Ω) (hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2))
    (hU : ∀ p : SpaceTime, p.1 ≤ s + m → Integrable (fun ω => u ω p.1 p.2 ^ 2) P ∧
      (∫ ω, u ω p.1 p.2 ^ 2 ∂P) ≤ M)
    (hCtrl : Measurable (fun z : Ω × SpaceTime => selectedReplayControl event s m a w C τ z.1 z.2.1 z.2.2)) :
    let source := regularizedDriftSource η (selectedReplayControl event s m a w C τ) u
    Integrable (fun z => source z.1 z.2.1 z.2.2) (noiseProductMeasure P) ∧
    ∀ᵐ ω ∂P, Integrable (fun p => source ω p.1 p.2) ((volume.restrict (Ioc s (s + m))).prod volume) := by
  intro source
  have h := integrable_regularizedSource_of_support hη (selectedReplayControl event s m a w C τ) u hCtrl hu
    (show 0 ≤ 2 * |a| * B by positivity) ?_ hU (A := A) ?_
  · refine ⟨h.1, h.2.mono ?_⟩
    intro ω hω
    exact hω.mono_measure (slabIntensity_le hs)
  · intro ω r x
    unfold selectedReplayControl
    split
    · rw [abs_mul]
      exact mul_le_mul (abs_clippedTiltDrift_le a (C r ω)) (hW ω x) (abs_nonneg _) (by positivity)
    · simp only [abs_zero]
      positivity
  · intro ω r x hr h
    unfold selectedReplayControl
    split
    · rename_i hh
      rw [hSupp ω x (fun hx => h ⟨⟨hr, hh.2.1.2⟩, hx⟩), mul_zero]
    · rfl

/-- Multiplication by a bounded sample weight and a bounded spatial
test preserves joint integrability of a source rate on a slot. -/
theorem integrable_testedSourceRate_mul {s t : ℝ} (hs : 0 ≤ s)
    (source : Field Ω) (hSource : Measurable (fun z : Ω × SpaceTime => source z.1 z.2.1 z.2.2))
    (hI : Integrable (fun z : Ω × SpaceTime => source z.1 z.2.1 z.2.2) (noiseProductMeasure P))
    {A : Ω → ℝ} {φ : ℝ → ℝ} (hA : Measurable A) (hφ : Measurable φ)
    {K B : ℝ} (hK : 0 ≤ K)
    (hAB : ∀ᵐ ω ∂P, |A ω| ≤ K) (hφB : ∀ x, |φ x| ≤ B) :
    Integrable (fun z : ℝ × Ω => A z.2 * ∫ x, φ x * source z.2 z.1 x)
      ((volume.restrict (Ioc s t)).prod P) := by
  let μ := (volume : Measure ℝ).restrict (Ioc s t)
  let ν := μ.prod (volume : Measure ℝ)
  have hμ : P.prod ν =
      (noiseProductMeasure P).restrict ((univ : Set Ω) ×ˢ (Ioc s t ×ˢ (univ : Set ℝ))) := by
    have hν : intensity.restrict (Ioc s t ×ˢ (univ : Set ℝ)) = ν := by
      rw [intensity_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_restrict measurableSet_Ioc]
      rw [inter_eq_left.mpr (show Ioc s t ⊆ Ioi 0 from fun _ hp => hs.trans_lt hp.1)]
    rw [noiseProductMeasure, ← Measure.prod_restrict, Measure.restrict_univ, hν]
  let weighted (z : Ω × SpaceTime) := A z.1 * (φ z.2.2 * source z.1 z.2.1 z.2.2)
  have hw : Measurable weighted := (hA.comp measurable_fst).mul ((hφ.comp measurable_snd.snd).mul hSource)
  have hProd : Integrable weighted (P.prod ν) := by
    rw [hμ]
    have hWb : ∀ᵐ z ∂noiseProductMeasure P, |A z.1| ≤ K :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_le (hA.abs.comp measurable_fst) measurable_const)).2
        (hAB.mono fun _ hω => ae_of_all _ fun _ => hω)
    have hIz := (hI.norm.const_mul (K * B)).integrableOn
      (s := (univ : Set Ω) ×ˢ (Ioc s t ×ˢ (univ : Set ℝ)))
    refine hIz.mono' hw.aestronglyMeasurable ?_
    filter_upwards [hWb.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hz (hφB z.2.2) (abs_nonneg _) hK) (abs_nonneg _)
  have hAssoc := (measurePreserving_prodAssoc P μ (volume : Measure ℝ)).integrable_comp_of_integrable hProd
  have hRate := hAssoc.integral_prod_left.swap
  change Integrable (fun z : ℝ × Ω => ∫ x, A z.2 * (φ x * source z.2 z.1 x)) (μ.prod P) at hRate
  simpa only [integral_const_mul] using hRate

end SBM
