import SBM.PositiveStoppedSpatialRate

open Filter MeasureTheory ProbabilityTheory Set

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The original selected expectation of a signed stopped spatial
primitive is bounded by the normalized absolute primitive under the
selected size bias and the common upper bound of the freeze mass. -/
theorem stopped_spatial_expectation_le_of_normalized
    (F : Filtration ℝ mΩ) {a t : ℝ} (hat : a ≤ t)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F τ)
    {E : Set Ω} (hEP : P E ≠ 0)
    {f : Ω × SpaceTime → ℝ} (hfm : Measurable f)
    (hF : ∀ r ∈ Ioc a t, Measurable[(F r).prod (borel ℝ)] (fun p : Ω × ℝ => f (p.1,r,p.2)))
    (hI : Integrable f (P.prod ((volume.restrict (Ioc a t)).prod volume)))
    {A M : ℝ → Ω → ℝ} {d : Ω → ℝ}
    (hd : Measurable d) {B C : ℝ} (hdB : ∀ ω, ‖d ω‖ ≤ B) (hC : 0 ≤ C)
    (hA : ∀ r ∈ Ioc a t, Measurable (A r))
    (hM : ∀ r ∈ Ioc a t, Measurable[F r] (M r))
    (hA₀ : ∀ r ∈ Ioc a t, 0 ≤ᵐ[P[|E]] A r)
    (hTrim : ∀ r ∈ Ioc a t,
      Q.trim (F.le r) = (likelihoodMeasure (P[|E]) (A r)).trim (F.le r))
    (hId : ∀ r ∈ Ioc a t, ∀ᵐ ω ∂P[|E],
      A r ω = d ω * M r ω ∧ (r ≤ τ ω → 0 < M r ω ∧ 1 ≤ C * d ω)) :
    let P₀ := P[|E]
    let ν := volume.restrict (Ioc a t)
    let R (p : Ω × ℝ) := if p.2 ≤ τ p.1 then (∫ x, |f (p.1,p.2,x)|) / M p.2 p.1 else 0
    Integrable R (Q.prod ν) →
    (∫ ω, (∫ r in a..t, if r ≤ τ ω then ∫ x, f (ω,r,x) else 0) ∂P₀) ≤
      C * ∫ p, R p ∂Q.prod ν := by
  intro P₀ ν R hR
  letI : IsProbabilityMeasure P₀ := cond_isProbabilityMeasure hEP
  obtain ⟨hZm, hZ, hZ₀, hZi, hSigned⟩ := stopped_abs_spatial_rate_bound F hτ hat hEP hfm hF hI
  let Z (r : ℝ) (ω : Ω) := if r ≤ τ ω then ∫ x, |f (ω,r,x)| else 0
  have he (p : Ω × ℝ) : Z p.2 p.1 / M p.2 p.1 = R p := by
    by_cases h : p.2 ≤ τ p.1
    · rw [show Z p.2 p.1 = _ from if_pos h, show R p = _ from if_pos h]
    · rw [show Z p.2 p.1 = 0 from if_neg h, show R p = 0 from if_neg h, zero_div]
  have hR' : Integrable (fun z : Ω × ℝ => Z z.2 z.1 / M z.2 z.1) (Q.prod ν) :=
    hR.congr (ae_of_all _ fun p => (he p).symm)
  have hdI : Integrable (fun z : Ω × ℝ => d z.1 * Z z.2 z.1) (P₀.prod ν) :=
    hZi.bdd_mul (hd.comp measurable_fst).aestronglyMeasurable ⟨B, fun p => hdB p.1⟩
  have hData (r : ℝ) (hr : r ∈ Ioc a t) : ∀ᵐ ω ∂P₀,
      A r ω = d ω * M r ω ∧ (Z r ω ≠ 0 → 0 < M r ω ∧ 1 ≤ C * d ω) := by
    filter_upwards [hId r hr] with ω hw
    exact ⟨hw.1, fun hz => hw.2 (by_contra fun h => hz (if_neg h))⟩
  refine hSigned.trans (le_trans
    (integrated_selected_stopped_over_mass_le F hC hZ hM hA hA₀ hTrim
      (fun _ _ => ae_of_all _ (hZ₀ _)) hData hZi hdI hR') ?_)
  rw [← integral_prod _ hR', integral_congr_ae (ae_of_all _ he)]

end SBM
