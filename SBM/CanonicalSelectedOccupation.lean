import SBM.CanonicalSelectedMacrobox
import SBM.CanonicalSelectedOccupationMoments

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSampler SBM.SelectionSignProjection SBM.SelectionSignedSourceMass
open SBM.SelectionSourceBudget SBM.SelectionSourceMacrobox SBM.SelectionScreenedVariance

namespace SBM

variable {Seed Base : Type} [MeasurableSpace Seed] [MeasurableSpace Base]
variable {ν : Measure Seed} [IsProbabilityMeasure ν] {μ : Measure Base}
variable {η m D : ℝ} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set (AuxiliarySample gaussianNoiseMeasure ν)}
variable {X : ℕ → AuxiliarySample gaussianNoiseMeasure ν → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

set_option maxHeartbeats 2400000 in
/-- The actual source occupation under the canonical selected incoming
law has moments uniform in the mesh and the regularization. -/
theorem RegularizedCanonicalSlotAlignment.selected_occupation_of_canonical_screens
    (hη : 0 < η)
    (J : RegularizedCanonicalSlotAlignment (canonicalWhiteNoise.withAuxiliary ν) μ η m D
      (canonicalRegularizedTent hη ∘ auxiliaryFst) w n A X select center field control)
    (hm : 0 < m) (i : ℕ) (hs : 0 < sourceGridClock m i)
    (hE : MeasurableSet[(gaussianNoiseBasis.withAuxiliary ν).filtration (sourceGridClock m i)] (A i))
    (hEP : auxiliaryMeasure gaussianNoiseMeasure ν (A i) ≠ 0)
    (hX : Measurable[(gaussianNoiseBasis.withAuxiliary ν).filtration (sourceGridClock m i)] (X i))
    {R : ℝ} (hRX : ∀ ω, |X i ω| ≤ R)
    (hwi : Integrable w) (hwm : Measurable w) (hw₀ : ∀ y, 0 ≤ w y)
    (hsupp : ∀ y ∉ Icc (-2 : ℝ) 2, w y = 0)
    {b l C : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8) (hl : 0 < l) (hC : 0 < C)
    (hStart : ∀ᵐ ω ∂(auxiliaryMeasure gaussianNoiseMeasure ν)[|A i],
      l * m ≤ rowLocalMass m (canonicalRegularizedTent hη (auxiliaryFst ω) (sourceGridClock m i)) (X i ω) ∧
      rowGaussianAverage b m (canonicalRegularizedTent hη (auxiliaryFst ω) (sourceGridClock m i)) (X i ω) ≤ C) :
    let s := sourceGridClock m i
    let Q := (auxiliaryMeasure gaussianNoiseMeasure ν)[|A i]
    let U := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (8 * b)) * C
    let L := ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-4)) * l
    let K := 8 * U ^ 2 + 8 * kernelConstant * U
    η / Real.sqrt m ≤ L / 8 →
    let M (ω : AuxiliarySample gaussianNoiseMeasure ν) := normalizedMass m s (J.occupation i ω)
    MemLp M 2 Q ∧
    (Real.sqrt (L / 2) / 2 * ((L / 2) ^ 2 / K)) * ((1 / 2) * ∫ y in Icc (-1 : ℝ) 1, w y)
        ≤ (∫ ω, M ω ∂Q) ∧
    (∫ ω, M ω ^ 2 ∂Q) ≤ 2 * U * (∫ y, w y) ^ 2 := by
  intro s Q U L K hsmall M
  let P := auxiliaryMeasure gaussianNoiseMeasure ν
  let Ω := AuxiliarySample gaussianNoiseMeasure ν
  let u : Field Ω := canonicalRegularizedTent hη ∘ auxiliaryFst
  let F := gaussianNoiseBasis.withAuxiliary ν
  let v : Field Ω := canonicalSelectedReference hη
  have hu : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) :=
    ((canonicalRegularizedTent_spec hη).1.mono gaussianNoiseBasis.predictable_le le_rfl).comp
      (measurePreserving_auxiliary_fst.measurable.prodMap measurable_id)
  have hXm : Measurable (X i) := hX.mono (F.filtration.le s) le_rfl
  have hU : 0 < U := by dsimp [U]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hK : 0 < K := by
    dsimp [K]
    have hKn : 0 < kernelConstant := by unfold kernelConstant; positivity
    positivity
  let V (z : Ω × SpaceTime) := rescaledField m s (X i z.1)
    (fun q => v z.1 q.1 q.2) z.2.1 z.2.2
  have hbox (z : SpaceTime) (hz : z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2) :
      Integrable (fun ω => V (ω,z)) Q ∧
      (∫ ω, V (ω,z) ∂Q) ≤ U * z.1 ^ (-(1 / 2 : ℝ)) ∧
      ((1 / 2 : ℝ) ≤ z.1 → MemLp (fun ω => V (ω,z)) 2 Q ∧ (∫ ω, V (ω,z) ^ 2 ∂Q) ≤ K) ∧
      ((1 / 2 : ℝ) ≤ z.1 → |z.2| ≤ 1 → L ≤ ∫ ω, V (ω,z) ∂Q) :=
    canonical_selected_macrobox_moments hη hs hm hz.1 (abs_le.mpr hz.2) hE hEP hX hRX
      hb₀ hb hC.le hStart
  have hIn (z : SpaceTime) (hz : z ∈ occupationWindow) :
      z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 := by
    exact ⟨⟨(by norm_num : 0 < (1/2 : ℝ)).trans_le hz.1.1,hz.1.2⟩,
      ⟨(by norm_num : (-2 : ℝ) ≤ -1).trans hz.2.1,hz.2.2.trans (by norm_num)⟩⟩
  exact J.selected_occupation_moments_of_macrobox_version hη.le hm i hEP hXm hu v
    (measurable_canonicalSelectedReference hη) (fun _ _ _ => le_max_right _ _)
    (fun _ ht x => canonicalSelectedReference_ae_eq hη ht x) hwi hwm hw₀ hsupp hL hK hsmall
    (fun z hz => (hbox z hz).1) (fun z hz => (hbox z hz).2.1)
    (fun z hz => (hbox z (hIn z hz)).2.2.2 hz.1.1 (abs_le.mpr hz.2))
    (fun z hz => ((hbox z (hIn z hz)).2.2.1 hz.1.1).1)
    (fun z hz => ((hbox z (hIn z hz)).2.2.1 hz.1.1).2)

end SBM
