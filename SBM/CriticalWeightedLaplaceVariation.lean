import SBM.CriticalWeightedLaplaceTest
import SBM.SelectionLaplaceMoments

open MeasureTheory Set Filter Function
open SBM.SelectionLaplaceMoments

namespace SBM

/-- A fixed nonnegative pairing supplies a bounded weight for the
right derivative of a Laplace transform in a second pairing. -/
theorem weighted_laplace_hasDerivWithinAt_zero {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {x y w : Z → ℝ} (hx : Measurable x) (hy : Measurable y)
    (hx₀ : ∀ᵐ z ∂μ, 0 ≤ x z) (hy₀ : ∀ᵐ z ∂μ, 0 ≤ y z)
    (hw : Integrable w μ) (hwy : Integrable (fun z => w z * y z) μ) :
    HasDerivWithinAt (fun θ => ∫ z, w z * Real.exp (-(x z + θ * y z)) ∂μ)
      (-(∫ z, w z * y z * Real.exp (-x z) ∂μ)) (Ici 0) 0 := by
  let w₀ (z : Z) := w z * Real.exp (-x z)
  have hw₀ : Integrable w₀ μ := by
    simpa only [one_mul] using integrable_mul_laplace hw hx hx₀ (q := 1) zero_le_one
  have hw₀y : Integrable (fun z => w₀ z * y z) μ := by
    simpa only [w₀, one_mul, mul_right_comm (w _)] using
      integrable_mul_laplace hwy hx hx₀ (q := 1) zero_le_one
  have he := laplace_hasDerivWithinAt hw₀ hy hy₀ hw₀y (a := 0) le_rfl
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, w₀,
    mul_right_comm (w _)] at he
  have hEq (θ : ℝ) : (∫ z, w z * Real.exp (-(x z + θ * y z)) ∂μ) =
      ∫ z, w z * Real.exp (-x z) * Real.exp (-(θ * y z)) ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by simp only [neg_add, Real.exp_add, mul_assoc]
  simpa only [hEq] using he

/-- Differentiate the scalar expected Itô identity in the second pairing.
D, C and Q are its constant, linear and quadratic rate terms.
The resulting mixed drift keeps the exact cross rate. -/
theorem weighted_exponential_identity_of_laplace {Z S : Type*} [MeasurableSpace Z] [MeasurableSpace S]
    {μ : Measure Z} {ν : Measure S}
    {X₀ X₁ Y₀ Y₁ : Z → ℝ} {X Y D C Q : S → ℝ}
    (hX₀m : Measurable X₀) (hX₁m : Measurable X₁) (hY₀m : Measurable Y₀) (hY₁m : Measurable Y₁)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX₀ : ∀ᵐ z ∂μ, 0 ≤ X₀ z) (hX₁ : ∀ᵐ z ∂μ, 0 ≤ X₁ z)
    (hY₀ : ∀ᵐ z ∂μ, 0 ≤ Y₀ z) (hY₁ : ∀ᵐ z ∂μ, 0 ≤ Y₁ z)
    (hX : ∀ᵐ z ∂ν, 0 ≤ X z) (hY : ∀ᵐ z ∂ν, 0 ≤ Y z)
    (hFin : IsFiniteMeasure μ) (hY₀i : Integrable Y₀ μ) (hY₁i : Integrable Y₁ μ)
    (hD : Integrable D ν) (hC : Integrable C ν) (hQ : Integrable Q ν)
    (hDY : Integrable (fun z => D z * Y z) ν)
    (hCY : Integrable (fun z => C z * Y z) ν)
    (hQY : Integrable (fun z => Q z * Y z) ν)
    (hEq : ∀ θ ≥ 0, (∫ z, Real.exp (-(X₁ z + θ * Y₁ z)) ∂μ) =
      (∫ z, Real.exp (-(X₀ z + θ * Y₀ z)) ∂μ) +
      (∫ z, D z * Real.exp (-(X z + θ * Y z)) ∂ν) +
      θ * (∫ z, C z * Real.exp (-(X z + θ * Y z)) ∂ν) +
      θ ^ 2 * (∫ z, Q z * Real.exp (-(X z + θ * Y z)) ∂ν)) :
    (∫ z, Y₁ z * Real.exp (-X₁ z) ∂μ) =
      (∫ z, Y₀ z * Real.exp (-X₀ z) ∂μ) +
      (∫ z, D z * Y z * Real.exp (-X z) ∂ν) -
      (∫ z, C z * Real.exp (-X z) ∂ν) := by
  letI := hFin
  have hF₀ := weighted_laplace_hasDerivWithinAt_zero hX₀m hY₀m hX₀ hY₀
    (integrable_const (1 : ℝ)) (by simpa only [one_mul] using hY₀i)
  have hF₁ := weighted_laplace_hasDerivWithinAt_zero hX₁m hY₁m hX₁ hY₁
    (integrable_const (1 : ℝ)) (by simpa only [one_mul] using hY₁i)
  simp only [one_mul] at hF₀ hF₁
  have hDL := weighted_laplace_hasDerivWithinAt_zero hXm hYm hX hY hD hDY
  have hCL := weighted_laplace_hasDerivWithinAt_zero hXm hYm hX hY hC hCY
  have hQL := weighted_laplace_hasDerivWithinAt_zero hXm hYm hX hY hQ hQY
  have hLin := (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.mul hCL
  have hQuad := ((hasDerivAt_id (0 : ℝ)).pow 2).hasDerivWithinAt.mul hQL
  have hR := ((hF₀.add hDL).add hLin).add hQuad
  have hBoth := hR.congr hEq (hEq 0 le_rfl)
  have hUnique : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 :=
    uniqueDiffWithinAt_Ici (0 : ℝ)
  have h := (hF₁.derivWithin hUnique).symm.trans (hBoth.derivWithin hUnique)
  simp only [Pi.mul_apply, id_eq, zero_mul, mul_zero, one_mul, add_zero, pow_succ, pow_zero, Nat.cast_two] at h
  linarith

/-- Apply right differentiation directly to a time-integrated scalar
Laplace identity. The weights keep the original time-probability law. -/
theorem weighted_exponential_identity_of_time_laplace
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} (hT : 0 ≤ T) (X Y D C Q : ℝ → Ω → ℝ)
    (hXm : Measurable (uncurry X)) (hYm : Measurable (uncurry Y))
    (hX₀ : ∀ r ∈ Icc 0 T, ∀ᵐ ω ∂P, 0 ≤ X r ω)
    (hY₀ : ∀ r ∈ Icc 0 T, ∀ᵐ ω ∂P, 0 ≤ Y r ω)
    (hY₀i : Integrable (Y 0) P) (hYTi : Integrable (Y T) P)
    (hDi : Integrable (uncurry D) ((volume.restrict (Ioc (0 : ℝ) T)).prod P))
    (hCi : Integrable (uncurry C) ((volume.restrict (Ioc (0 : ℝ) T)).prod P))
    (hQi : Integrable (uncurry Q) ((volume.restrict (Ioc (0 : ℝ) T)).prod P))
    (hDY : Integrable (fun z : ℝ × Ω => D z.1 z.2 * Y z.1 z.2)
      ((volume.restrict (Ioc (0 : ℝ) T)).prod P))
    (hCY : Integrable (fun z : ℝ × Ω => C z.1 z.2 * Y z.1 z.2)
      ((volume.restrict (Ioc (0 : ℝ) T)).prod P))
    (hQY : Integrable (fun z : ℝ × Ω => Q z.1 z.2 * Y z.1 z.2)
      ((volume.restrict (Ioc (0 : ℝ) T)).prod P))
    (hLaplace : ∀ θ ≥ 0,
      (∫ ω, Real.exp (-(X T ω + θ * Y T ω)) ∂P) =
        (∫ ω, Real.exp (-(X 0 ω + θ * Y 0 ω)) ∂P) +
        ∫ r in Ioc 0 T, ∫ ω, Real.exp (-(X r ω + θ * Y r ω)) *
          (D r ω + θ * C r ω + θ ^ 2 * Q r ω) ∂P) :
    (∫ ω, Real.exp (-X T ω) * Y T ω ∂P) =
      (∫ ω, Real.exp (-X 0 ω) * Y 0 ω ∂P) +
      ∫ r in Ioc 0 T, ∫ ω, Real.exp (-X r ω) * (Y r ω * D r ω - C r ω) ∂P := by
  let ν := (volume.restrict (Ioc (0 : ℝ) T)).prod P
  have hXp : ∀ᵐ z ∂ν, 0 ≤ uncurry X z := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hXm)).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with r hr
    exact hX₀ r (Ioc_subset_Icc_self hr)
  have hYp : ∀ᵐ z ∂ν, 0 ≤ uncurry Y z := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hYm)).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with r hr
    exact hY₀ r (Ioc_subset_Icc_self hr)
  have hMeas (W : ℝ → Ω → ℝ) (r : ℝ) (hW : Measurable (uncurry W)) : Measurable (W r) :=
    hW.comp (measurable_const.prodMk measurable_id)
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have h₁ : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hExpI {w : ℝ × Ω → ℝ} (hw : Integrable w ν) {θ : ℝ} (hθ : 0 ≤ θ) :
      Integrable (fun z => w z * Real.exp (-(uncurry X z + θ * uncurry Y z))) ν := by
    have hXθ : ∀ᵐ z ∂ν, 0 ≤ uncurry X z + θ * uncurry Y z := by
      filter_upwards [hXp, hYp] with z hx hy using add_nonneg hx (mul_nonneg hθ hy)
    simpa only [one_mul] using integrable_mul_laplace hw
      (hXm.add (hYm.const_mul θ)) hXθ (q := 1) zero_le_one
  have hLaplace' (θ : ℝ) (hθ : 0 ≤ θ) :
      (∫ ω, Real.exp (-(X T ω + θ * Y T ω)) ∂P) =
        (∫ ω, Real.exp (-(X 0 ω + θ * Y 0 ω)) ∂P) +
        (∫ z, D z.1 z.2 * Real.exp (-(X z.1 z.2 + θ * Y z.1 z.2)) ∂ν) +
        θ * (∫ z, C z.1 z.2 * Real.exp (-(X z.1 z.2 + θ * Y z.1 z.2)) ∂ν) +
        θ ^ 2 * (∫ z, Q z.1 z.2 * Real.exp (-(X z.1 z.2 + θ * Y z.1 z.2)) ∂ν) := by
    let A (w : ℝ → Ω → ℝ) (z : ℝ × Ω) :=
      w z.1 z.2 * Real.exp (-(X z.1 z.2 + θ * Y z.1 z.2))
    have hD : Integrable (A D) ν := hExpI hDi hθ
    have hC : Integrable (A C) ν := hExpI hCi hθ
    have hQ : Integrable (A Q) ν := hExpI hQi hθ
    have hSum : Integrable (fun z => A D z + θ * A C z + θ ^ 2 * A Q z) ν :=
      (hD.add (hC.const_mul _)).add (hQ.const_mul _)
    have h := hLaplace θ hθ
    have he : (∫ r in Ioc (0 : ℝ) T, ∫ ω, Real.exp (-(X r ω + θ * Y r ω)) *
        (D r ω + θ * C r ω + θ ^ 2 * Q r ω) ∂P) =
        ∫ z, A D z + θ * A C z + θ ^ 2 * A Q z ∂ν := by
      rw [integral_prod _ hSum]
      congr 1
      funext r
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by dsimp only [A]; ring
    have hSumEq := integral_add (hD.add (hC.const_mul θ)) (hQ.const_mul (θ ^ 2))
    simp only [Pi.add_apply] at hSumEq
    rw [he, hSumEq, integral_add hD (hC.const_mul θ), integral_const_mul, integral_const_mul] at h
    change _ = _ + _ + _ + _
    simpa only [add_assoc] using h
  have H := weighted_exponential_identity_of_laplace (hMeas X 0 hXm) (hMeas X T hXm)
    (hMeas Y 0 hYm) (hMeas Y T hYm) hXm hYm (hX₀ 0 h₀) (hX₀ T h₁)
    (hY₀ 0 h₀) (hY₀ T h₁) hXp hYp inferInstance hY₀i hYTi hDi hCi hQi hDY hCY hQY hLaplace'
  have hD : Integrable (fun z : ℝ × Ω => D z.1 z.2 * Y z.1 z.2 * Real.exp (-X z.1 z.2)) ν := by
    simpa only [one_mul] using integrable_mul_laplace hDY hXm hXp (q := 1) zero_le_one
  have hC : Integrable (fun z : ℝ × Ω => C z.1 z.2 * Real.exp (-X z.1 z.2)) ν := by
    simpa only [one_mul] using integrable_mul_laplace hCi hXm hXp (q := 1) zero_le_one
  have he :
      (∫ z : ℝ × Ω, D z.1 z.2 * Y z.1 z.2 * Real.exp (-X z.1 z.2) ∂ν) -
        (∫ z : ℝ × Ω, C z.1 z.2 * Real.exp (-X z.1 z.2) ∂ν) =
      ∫ r in Ioc 0 T, ∫ ω, Real.exp (-X r ω) * (Y r ω * D r ω - C r ω) ∂P := by
    have hi : Integrable (fun z : ℝ × Ω =>
      D z.1 z.2 * Y z.1 z.2 * Real.exp (-X z.1 z.2) - C z.1 z.2 * Real.exp (-X z.1 z.2)) ν :=
      hD.sub hC
    rw [← integral_sub hD hC, integral_prod _ hi]
    congr 1
    funext r
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by ring
  simp only [uncurry] at H
  rw [add_sub_assoc, he] at H
  simpa only [mul_comm (Real.exp (-X T _)), mul_comm (Real.exp (-X 0 _))] using H

end SBM
