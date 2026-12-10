import SBM.CriticalWeightedPairRates
import SBM.CriticalWeightedLaplaceVariation
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Filter Function

namespace SBM

/-- The three coefficients of the scalar Laplace drift are controlled
by the same actual upper-field mass. -/
theorem critical_weighted_component_rate_bounds
    {η M B : ℝ} (hη : 0 ≤ η)
    {u v G ψ : ℝ → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hG : Measurable G) (hψ : Measurable ψ) (hui : Integrable u) (hvi : Integrable v)
    (h₀ : ∀ x, 0 ≤ v x) (hOrd : ∀ x, v x ≤ u x)
    (hG₀ : ∀ x, 0 ≤ G x) (hψ₀ : ∀ x, 0 ≤ ψ x)
    (hGB : ∀ x, |G x| ≤ M) (hψB : ∀ x, |ψ x| ≤ B) :
    let g (x : ℝ) := G x * regularizedCoeff η (v x)
    let k (x : ℝ) := ψ x * (regularizedCoeff η (u x) - regularizedCoeff η (v x))
    let D := (∫ x, g x ^ 2) / 2 - ∫ x, (1 / 2 : ℝ) * G x ^ 2 * v x
    let C := ∫ x, g x * k x
    let Q := (∫ x, k x ^ 2) / 2
    let A := 4 * (M ^ 2 + B ^ 2) * ∫ x, u x
    |D| ≤ A ∧ |C| ≤ A ∧ |Q| ≤ A := by
  intro g k D C Q A
  have hRate := critical_weighted_pair_rate_bounds (θ := 1) hη hu hv hG hψ hui hvi h₀ hOrd hGB hψB
  have hα₀ : 0 ≤ (∫ x, g x ^ 2) := integral_nonneg fun x => sq_nonneg _
  have hβ₀ : 0 ≤ (∫ x, k x ^ 2) := integral_nonneg fun x => sq_nonneg _
  have hγ₀ : 0 ≤ C := by
    apply integral_nonneg
    intro x
    have hσ : regularizedCoeff η (v x) ≤ regularizedCoeff η (u x) := by
      unfold regularizedCoeff
      exact sub_le_sub_right (Real.sqrt_le_sqrt (add_le_add_right (max_le_max (hOrd x) le_rfl) η)) _
    exact mul_nonneg (mul_nonneg (hG₀ x) (regularizedCoeff_nonneg _ _))
      (mul_nonneg (hψ₀ x) (sub_nonneg.mpr hσ))
  have hGv₀ : 0 ≤ (∫ x, (1 / 2 : ℝ) * G x ^ 2 * v x) :=
    integral_nonneg fun x => mul_nonneg (by positivity) (h₀ x)
  have hRate' :
      |∫ x, (1 / 2 : ℝ) * G x ^ 2 * v x| ≤ 2 * (M ^ 2 + B ^ 2) * ∫ x, u x ∧
      (∫ x, g x ^ 2) + 2 * C + (∫ x, k x ^ 2) ≤ 2 * (M ^ 2 + B ^ 2) * ∫ x, u x := by
    simpa only [g, k, C, one_pow, one_mul, mul_one, ← pow_two] using And.intro hRate.1 hRate.2.2
  rw [abs_of_nonneg hGv₀] at hRate'
  have hBase : 0 ≤ 2 * (M ^ 2 + B ^ 2) * ∫ x, u x :=
    mul_nonneg (by positivity) (integral_nonneg fun x => (h₀ x).trans (hOrd x))
  unfold A D Q
  rw [abs_of_nonneg hγ₀, abs_of_nonneg (div_nonneg hβ₀ (by norm_num))]
  refine ⟨(abs_sub _ _).trans ?_, ?_, ?_⟩
  · rw [abs_of_nonneg hGv₀, abs_of_nonneg (div_nonneg hα₀ (by norm_num))]
    linarith only [hRate'.1, hRate'.2, hBase, hβ₀, hγ₀]
  · linarith only [hRate'.2, hBase, hα₀, hβ₀]
  · linarith only [hRate'.2, hBase, hα₀, hγ₀]

/-- A density bounded by a square-integrable mass is integrable on a
finite law, and multiplication by a second mass-bounded factor
preserves integrability. -/
theorem integrable_mass_bounded_weight_and_product
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {L f g : Z → ℝ} (hL : MemLp L 2 μ) (hf : Measurable f) (hg : Measurable g)
    {A B : ℝ} (hA : 0 ≤ A)
    (hfB : ∀ᵐ z ∂μ, |f z| ≤ A * L z) (hgB : ∀ᵐ z ∂μ, |g z| ≤ B * L z) :
    Integrable f μ ∧ Integrable (fun z => f z * g z) μ := by
  have hLi : Integrable L μ := hL.integrable (by norm_num)
  refine ⟨(hLi.norm.const_mul A).mono' hf.aestronglyMeasurable ?_,
    (hL.integrable_sq.const_mul (A * B)).mono' (hf.mul hg).aestronglyMeasurable ?_⟩
  · exact hfB.mono fun z hz => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact hz.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA)
  · filter_upwards [hfB, hgB] with z hfa hgb
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul hfa hgb (abs_nonneg _) ((abs_nonneg _).trans hfa)).trans_eq ?_
    ring

/-- The actual mass-moment bounds suffice to differentiate the scalar
Laplace evolution and recover the expected weighted product. -/
theorem weighted_exponential_identity_of_mass_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T A B : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (X Y D C Q L : ℝ → Ω → ℝ)
    (hXm : Measurable (uncurry X)) (hYm : Measurable (uncurry Y))
    (hDm : Measurable (uncurry D)) (hCm : Measurable (uncurry C)) (hQm : Measurable (uncurry Q))
    (hX₀ : ∀ r ∈ Icc 0 T, ∀ᵐ ω ∂P, 0 ≤ X r ω)
    (hY₀ : ∀ r ∈ Icc 0 T, ∀ᵐ ω ∂P, 0 ≤ Y r ω)
    (hL : MemLp (uncurry L) 2 ((volume.restrict (Ioc (0 : ℝ) T)).prod P))
    (hLi : ∀ r ∈ Icc 0 T, Integrable (L r) P)
    (hYB : ∀ r ∈ Icc 0 T, ∀ᵐ ω ∂P, |Y r ω| ≤ B * L r ω)
    (hMY : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) T)).prod P, |Y z.1 z.2| ≤ B * L z.1 z.2)
    (hRates : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) T)).prod P,
      |D z.1 z.2| ≤ A * L z.1 z.2 ∧ |C z.1 z.2| ≤ A * L z.1 z.2 ∧ |Q z.1 z.2| ≤ A * L z.1 z.2)
    (hLaplace : ∀ θ ≥ 0,
      (∫ ω, Real.exp (-(X T ω + θ * Y T ω)) ∂P) =
        (∫ ω, Real.exp (-(X 0 ω + θ * Y 0 ω)) ∂P) +
        ∫ r in Ioc 0 T, ∫ ω, Real.exp (-(X r ω + θ * Y r ω)) *
          (D r ω + θ * C r ω + θ ^ 2 * Q r ω) ∂P) :
    (∫ ω, Real.exp (-X T ω) * Y T ω ∂P) =
      (∫ ω, Real.exp (-X 0 ω) * Y 0 ω ∂P) +
      ∫ r in Ioc 0 T, ∫ ω, Real.exp (-X r ω) * (Y r ω * D r ω - C r ω) ∂P := by
  let ν := volume.restrict (Ioc (0 : ℝ) T)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hYi (r : ℝ) (hr : r ∈ Icc 0 T) : Integrable (Y r) P := by
    refine ((hLi r hr).norm.const_mul B).mono'
      (hYm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact (hYB r hr).mono fun ω hω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact hω.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hB)
  obtain ⟨hDi, hDY⟩ := integrable_mass_bounded_weight_and_product hL hDm hYm hA
    (hRates.mono fun _ h => h.1) hMY
  obtain ⟨hCi, hCY⟩ := integrable_mass_bounded_weight_and_product hL hCm hYm hA
    (hRates.mono fun _ h => h.2.1) hMY
  obtain ⟨hQi, hQY⟩ := integrable_mass_bounded_weight_and_product hL hQm hYm hA
    (hRates.mono fun _ h => h.2.2) hMY
  exact weighted_exponential_identity_of_time_laplace hT X Y D C Q hXm hYm hX₀ hY₀
    (hYi 0 ⟨le_rfl, hT⟩) (hYi T ⟨hT, le_rfl⟩) hDi hCi hQi hDY hCY hQY hLaplace

end SBM
