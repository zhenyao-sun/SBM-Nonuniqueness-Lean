import SBM.RegularizedFrozenReplayMass
import SBM.TiltedMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The random-start gap likelihood is the normalized gap on a selected
start event, and has unit density elsewhere. -/
noncomputable def frozenGapLikelihood {a T : ℝ}
    (M : Icc a T → Ω → ℝ) (start : Icc a T) (A : Set Ω) (t : Icc a T) (ω : Ω) : ℝ :=
  if ω ∈ A then M t ω / M start ω else 1

/-- A nonnegative martingale with a random initial mass gives a
normalized likelihood on a start event where that mass is bounded below.
The normalization is measurable at the initial time. -/
theorem frozenGapLikelihood_martingale
    {a T : ℝ} (haT : a ≤ T) (ℱ : Filtration (Icc a T) mΩ)
    {M : Icc a T → Ω → ℝ} (hM : Martingale M ℱ P)
    (hM₀ : ∀ t ω, 0 ≤ M t ω)
    {A : Set Ω} (hA : MeasurableSet[ℱ ⟨a, le_rfl, haT⟩] A)
    {δ : ℝ} (hδ : 0 < δ) (hStart : ∀ ω ∈ A, δ ≤ M ⟨a, le_rfl, haT⟩ ω) :
    let start : Icc a T := ⟨a, le_rfl, haT⟩
    let L := frozenGapLikelihood M start A
    Martingale L ℱ P ∧ (∀ t ω, 0 ≤ L t ω) ∧ (∀ t, (∫ ω, L t ω ∂P) = 1) := by
  classical
  intro start L
  let c := A.indicator (fun ω => (M start ω)⁻¹)
  let d := Aᶜ.indicator (fun _ : Ω => (1 : ℝ))
  have hc : Measurable[ℱ start] c := ((hM.1 start).measurable.inv).indicator hA
  have hd : Measurable[ℱ start] d := measurable_const.indicator hA.compl
  have htime (t : Icc a T) : start ≤ t := t.property.1
  have hcB (ω : Ω) : ‖c ω‖ ≤ δ⁻¹ := by
    by_cases hω : ω ∈ A
    · have hPositive : 0 < M start ω := hδ.trans_le (hStart ω hω)
      simp only [c, indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hPositive.le)]
      exact (inv_le_inv₀ hPositive hδ).2 (hStart ω hω)
    · simp [c, hω, hδ.le]
  have hcI (t : Icc a T) : Integrable (c * M t) P :=
    (hM.integrable t).bdd_mul ((hc.mono (ℱ.le start) le_rfl).aestronglyMeasurable) ⟨δ⁻¹, hcB⟩
  have hdI : Integrable d P := (integrable_const (1 : ℝ)).indicator (ℱ.le start _ hA.compl)
  have hRep (t : Icc a T) : L t = c * M t + d := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [L, frozenGapLikelihood, c, d, hω, div_eq_inv_mul]
  have hL₀ : L start = fun _ => 1 := by
    funext ω
    by_cases hω : ω ∈ A
    · exact if_pos hω |>.trans (div_self (hδ.trans_le (hStart ω hω)).ne')
    · exact if_neg hω
  have hL : Martingale L ℱ P := by
    refine ⟨fun t => ?_, fun s t hst => ?_⟩
    · rw [hRep]
      exact (((hc.mono (ℱ.mono (htime t)) le_rfl).mul (hM.1 t).measurable).add
        (hd.mono (ℱ.mono (htime t)) le_rfl)).stronglyMeasurable
    · rw [hRep s, hRep t]
      have hSum := condExp_add (hcI t) hdI (ℱ s)
      have hPull := condExp_mul_of_stronglyMeasurable_left
        (hc.mono (ℱ.mono (htime s)) le_rfl).stronglyMeasurable (hcI t) (hM.integrable t)
      have hD := condExp_of_stronglyMeasurable (ℱ.le s)
        (hd.mono (ℱ.mono (htime s)) le_rfl).stronglyMeasurable hdI
      filter_upwards [hSum, hPull, hM.condExp_ae_eq hst] with ω h₁ h₂ h₃
      rw [h₁, Pi.add_apply, h₂, hD, Pi.mul_apply, h₃]
      rfl
  refine ⟨hL, ?_, fun t => ?_⟩
  · intro t ω
    change 0 ≤ if ω ∈ A then M t ω / M start ω else 1
    split
    · exact div_nonneg (hM₀ t ω) (hδ.le.trans (hStart ω ‹ω ∈ A›))
    · exact zero_le_one
  · rw [← integral_condExp (ℱ.le start), integral_congr_ae (hL.condExp_ae_eq (htime t)), hL₀]
    simp


/-- On the unforced part of two ordered frozen replays, the spatial
mass gap is a nonnegative martingale with a random initial value.
The clamped representative only changes undefined exceptional sections. -/
theorem RegularizedReplayState.frozen_gap_mass_martingale
    {η : ℝ} (hη : 0 ≤ η) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfI : Integrable f) (hgI : Integrable g)
    {Bf Bg : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (V : RegularizedReplayState W η (BoundedPredictableField.freeHeat g hg hBg))
    {a T A : ℝ} (ha : 0 < a)
    (hControlU : ∀ ω r x, a < r → U.control ω r x = 0)
    (hControlV : ∀ ω r x, a < r → V.control ω r x = 0)
    (hSupportU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupportV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPos : ∀ r ∈ Icc a T, ∀ ω x, 0 ≤ V.field ω r x)
    (hOrder : ∀ r ∈ Icc a T, ∀ ω x, V.field ω r x ≤ U.field ω r x) :
    let ℱ : Filtration (Icc a T) mΩ := ⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h,
      fun r => F.filtration.le r⟩
    let M (r : Icc a T) (ω : Ω) := max 0 ((∫ x, U.field ω r x) - ∫ x, V.field ω r x)
    Martingale M ℱ P ∧ ∀ r, M r =ᵐ[P] fun ω => (∫ x, U.field ω r x) - ∫ x, V.field ω r x := by
  intro ℱ M
  let massU (r : Icc a T) (ω : Ω) := ∫ x, U.field ω r x
  let massV (r : Icc a T) (ω : Ω) := ∫ x, V.field ω r x
  have hu₀ (r : Icc a T) (ω : Ω) (x : ℝ) : 0 ≤ U.field ω r x :=
    (hPos r r.property ω x).trans (hOrder r r.property ω x)
  have hiU (r : Icc a T) := U.integrable_spatial_field hη hf hfI hBf
    (ha.trans_le r.property.1) hSupportU (hu₀ r)
  have hiV (r : Icc a T) := V.integrable_spatial_field hη hg hgI hBg
    (ha.trans_le r.property.1) hSupportV (hPos r r.property)
  have hAe (r : Icc a T) : M r =ᵐ[P] (massU r - massV r) := by
    filter_upwards [(hiU r).prod_right_ae, (hiV r).prod_right_ae] with ω hU hV
    apply max_eq_right
    exact sub_nonneg.mpr (integral_mono hV hU (hOrder r r.property ω))
  have hMu (r : Icc a T) : StronglyMeasurable[ℱ r] (massU r) := by
    have hSec := F.measurable_predictable_section U.field_predictable (r : ℝ)
    letI : MeasurableSpace Ω := ℱ r
    exact hSec.stronglyMeasurable.integral_prod_right'
  have hMv (r : Icc a T) : StronglyMeasurable[ℱ r] (massV r) := by
    have hSec := F.measurable_predictable_section V.field_predictable (r : ℝ)
    letI : MeasurableSpace Ω := ℱ r
    exact hSec.stronglyMeasurable.integral_prod_right'
  refine ⟨⟨fun r => (measurable_const.max ((hMu r).sub (hMv r)).measurable).stronglyMeasurable,
    fun s t hst => ?_⟩, hAe⟩
  rcases eq_or_lt_of_le hst with he | hlt
  · subst t
    exact (condExp_of_stronglyMeasurable (F.filtration.le s)
      (measurable_const.max ((hMu s).sub (hMv s)).measurable).stronglyMeasurable
      (((hiU s).integral_prod_left.sub (hiV s).integral_prod_left).congr (hAe s).symm)).eventuallyEq
  have hSu (ω : Ω) (r y : ℝ) (hr : 0 < r) (h : (r, y) ∉ Ioc 0 (t : ℝ) ×ˢ Icc (-A) A) :
      U.control ω r y = 0 :=
    hSupportU ω r y hr (fun hp => h ⟨⟨hp.1.1, hp.1.2.trans t.property.1⟩, hp.2⟩)
  have hSv (ω : Ω) (r y : ℝ) (hr : 0 < r) (h : (r, y) ∉ Ioc 0 (t : ℝ) ×ˢ Icc (-A) A) :
      V.control ω r y = 0 :=
    hSupportV ω r y hr (fun hp => h ⟨⟨hp.1.1, hp.1.2.trans t.property.1⟩, hp.2⟩)
  have hrt : (s : ℝ) < t := hlt
  have hcu := U.condExp_spatial_mass_after_freeze hη hf hfI hBf (ha.trans_le s.property.1)
    s.property.1 hrt hControlU hSu (hu₀ s) (hu₀ t)
  have hcv := V.condExp_spatial_mass_after_freeze hη hg hgI hBg (ha.trans_le s.property.1)
    s.property.1 hrt hControlV hSv (hPos s s.property) (hPos t t.property)
  have hsub := condExp_sub (hiU t).integral_prod_left (hiV t).integral_prod_left (F.filtration s)
  have hCond : P[M t | ℱ s] =ᵐ[P] massU s - massV s := by
    refine (condExp_congr_ae (hAe t)).trans ?_
    filter_upwards [hsub, hcu, hcv] with ω he hu hv
    simpa only [Pi.sub_apply, hu, hv] using he
  exact hCond.trans (hAe s).symm


/-- The ordered frozen pair supplies the actual normalized gap
likelihood on a start-measurable event with positive initial gap. -/
theorem RegularizedReplayState.frozen_gap_likelihood_martingale
    {η : ℝ} (hη : 0 ≤ η) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfI : Integrable f) (hgI : Integrable g)
    {Bf Bg : ℝ} (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg)
    (U : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (V : RegularizedReplayState W η (BoundedPredictableField.freeHeat g hg hBg))
    {a T A : ℝ} (ha : 0 < a) (haT : a ≤ T)
    (hControlU : ∀ ω r x, a < r → U.control ω r x = 0)
    (hControlV : ∀ ω r x, a < r → V.control ω r x = 0)
    (hSupportU : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω r y = 0)
    (hSupportV : ∀ ω r y, 0 < r → (r, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω r y = 0)
    (hPos : ∀ r ∈ Icc a T, ∀ ω x, 0 ≤ V.field ω r x)
    (hOrder : ∀ r ∈ Icc a T, ∀ ω x, V.field ω r x ≤ U.field ω r x)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E)
    {δ : ℝ} (hδ : 0 < δ)
    (hStart : ∀ ω ∈ E, δ ≤ (∫ x, U.field ω a x) - ∫ x, V.field ω a x) :
    let ℱ : Filtration (Icc a T) mΩ := ⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h,
      fun r => F.filtration.le r⟩
    let M (r : Icc a T) (ω : Ω) := max 0 ((∫ x, U.field ω r x) - ∫ x, V.field ω r x)
    let L := frozenGapLikelihood M ⟨a, le_rfl, haT⟩ E
    Martingale L ℱ P ∧ (∀ t ω, 0 ≤ L t ω) ∧ (∀ t, (∫ ω, L t ω ∂P) = 1) := by
  intro ℱ M L
  obtain ⟨hm, _⟩ :=
    U.frozen_gap_mass_martingale hη hf hg hfI hgI hBf hBg V ha hControlU hControlV
      hSupportU hSupportV hPos hOrder
  exact frozenGapLikelihood_martingale haT ℱ (M := M) hm (fun _ _ => le_max_left _ _) hE hδ
    (fun ω hω => (hStart ω hω).trans (le_max_right _ _))

end SBM
