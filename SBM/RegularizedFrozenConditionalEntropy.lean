import SBM.RegularizedFrozenEntropy
import SBM.FrozenConditionalEntropy

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1900000 in
/-- The tested entropy identity for the actual frozen replay under an
initial event and bounded initial normalization. Both compensators
come from the same prescribed white noise before conditioning. -/
theorem PrescribedRegularizedMildOn.frozen_test_gap_conditional_entropy
    {η a T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hSrcB : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => b ω p.1 p.2) intensity)
    (hSrcC : ∀ᵐ ω ∂P, Integrable (fun p : SpaceTime => c ω p.1 p.2) intensity)
    (hFreezeB : ∀ ω r x, a < r → b ω r x = 0)
    (hFreezeC : ∀ ω r x, a < r → c ω r x = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ₁ : Integrable φ) (hφ₂ : Integrable (fun x => φ x ^ 2))
    (hΔ : Integrable (deriv (deriv φ))) {B C D : ℝ}
    (hB : ∀ x, |φ x| ≤ B) (hC : ∀ x, |deriv φ x| ≤ C)
    (hD : ∀ x, |deriv (deriv φ) x| ≤ D)
    (hOrder : ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, ∀ x, 0 ≤ v ω t x ∧ v ω t x ≤ u ω t x)
    (hSpatial : ∀ t ∈ Icc a T, ∀ᵐ ω ∂P, Integrable (u ω t) ∧ Integrable (v ω t))
    (L : ℝ → Ω → ℝ)
    (hL : Adapted (reindexFiltration F.filtration (frozenSlabTime a (T - a))
      (monotone_frozenSlabTime a (T - a))) L)
    (hLc : ∀ ω, Continuous (fun t => L t ω))
    (hMass : ∀ t ∈ Icc 0 (T - a), L t =ᵐ[P] fun ω => ∫ x, u ω (a + t) x)
    (hLi : Integrable (uncurry L) ((volume.restrict (Ioc 0 (T - a))).prod P))
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {mass₀ : ℝ} (hmass₀ : 0 ≤ mass₀) (hL₀ : ∀ᵐ ω ∂P[|E], L 0 ω ≤ mass₀)
    {w : Ω → ℝ} {D₀ : ℝ} (hD₀ : 0 ≤ D₀) (hw : StronglyMeasurable[F.filtration a] w) (hwB : ∀ ω, |w ω| ≤ D₀)
    {ν H : ℝ} (hν : 0 < ν) :
    let S := T - a
    let X (r : ℝ) (ω : Ω) := ∫ x, φ x * (u ω (a + r) x - v ω (a + r) x)
    let d (r : ℝ) (ω : Ω) := (1 / 2 : ℝ) * ∫ x, deriv (deriv φ) x *
      (u ω (a + r) x - v ω (a + r) x)
    let α (r : ℝ) (ω : Ω) := ∫ x, φ x ^ 2 *
      (regularizedCoeff η (u ω (a + r) x) - regularizedCoeff η (v ω (a + r) x)) ^ 2
    (∫ ω, criticalEntropyTest ν H (w ω * X S ω) ∂P[|E]) =
      (∫ ω, criticalEntropyTest ν H (w ω * X 0 ω) ∂P[|E]) +
        ∫ r in Ioc 0 S, ∫ ω,
          criticalEntropySlope ν H (w ω * X r ω) * (w ω * d r ω) +
          criticalEntropyCurvature ν H (w ω * X r ω) * (w ω ^ 2 * α r ω) / 2 ∂P[|E] := by
  intro S X d α
  let Q := P[|E]
  have hAC : Q ≪ P := cond_absolutelyContinuous
  let F' := reindexFiltration F.filtration (frozenSlabTime a S) (monotone_frozenSlabTime a S)
  have hS : 0 ≤ S := sub_nonneg.mpr haT
  obtain ⟨N, L', β, K₀, hK, hXm, hLa, hLc', hInit, hdm, hβm, hdi, hβi, hCap, hEq, hBracket, hβα⟩ :=
    U.exists_frozen_entropy_inputs hη ha haT hf hfI hBf V hb hc hSrcB hSrcC hFreezeB hFreezeC
      hφ hφ₁ hφ₂ hΔ hB hC hD hOrder hSpatial L hL hLc hMass hLi
  obtain ⟨Y, M, A, hYa, hM, hA, hYc, hMc, hAc, hZeros, hYe, _, hPath⟩ :=
    W.exists_frozen_shifted_scalar_test ha.le hS N X d β hXm hdi hβi hEq hBracket
  have hAfter (t : ℝ) : a ≤ frozenSlabTime a S t :=
    le_add_of_nonneg_right (le_min hS (le_max_left _ _))
  have hP0 : frozenSlabTime a S 0 = a := by simp [frozenSlabTime, min_eq_right hS]
  have hStart (t : ℝ) : F' 0 ≤ F' t := by
    change F.filtration (frozenSlabTime a S 0) ≤ F.filtration (frozenSlabTime a S t)
    rw [hP0]
    exact F.filtration.mono (hAfter t)
  have hwa (t : ℝ) : StronglyMeasurable[F' t] w := hw.mono (F.filtration.mono (hAfter t))
  let J := (D₀ + D₀ ^ 2) * (K₀ * mass₀)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hNorm : ∀ᵐ ω ∂Q, |w ω * Y 0 ω| ≤ J ∧ (|w ω| + w ω ^ 2) * L' 0 ω ≤ J := by
    filter_upwards [hAC.ae_le hInit, hL₀] with ω he hl
    have hB₀ := mul_le_mul_of_nonneg_left hl hK
    have hw₂ : w ω ^ 2 ≤ D₀ ^ 2 :=
      (sq_le_sq.mpr ((hwB ω).trans_eq (abs_of_nonneg hD₀).symm))
    rw [(hZeros ω).1, abs_mul]
    unfold J
    exact ⟨mul_le_mul ((hwB ω).trans (le_add_of_nonneg_right (sq_nonneg _))) (he.1.trans hB₀) (abs_nonneg _)
        (by positivity),
      (mul_le_mul_of_nonneg_left (he.2.trans_le hB₀) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (add_le_add (hwB ω) hw₂) (mul_nonneg hK hmass₀))⟩
  have hIt := expected_critical_entropy_of_initial_event (H := H) hS hν hJ hEP
    (frozenSlab_initial_event hS hE) hStart w hwa hwB Y M A L' d β hYa hLa hM hA hYc hMc hAc hLc'
    (fun ω => (hZeros ω).2.1) hNorm hdm hβm hdi hβi hCap hPath
  have hEnd (t : ℝ) (ht : t ∈ Icc 0 S) :
      (∫ ω, criticalEntropyTest ν H (w ω * Y t ω) ∂Q) =
        ∫ ω, criticalEntropyTest ν H (w ω * X t ω) ∂Q := by
    have he : Y t =ᵐ[Q] X t := hAC.ae_le (hYe t ht)
    exact integral_congr_ae (he.mono fun ω h => by simp only [h])
  rw [hEnd S ⟨hS, le_rfl⟩, hEnd 0 ⟨le_rfl, hS⟩] at hIt
  rw [hIt, Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ioc.symm]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0 : ℝ) S) measurableSet_Ioo] with r hr
  have he : Y r =ᵐ[Q] X r := hAC.ae_le (hYe r (Ioo_subset_Icc_self hr))
  exact integral_congr_ae <| he.mono fun ω h => by simp only [h, hβα r hr ω, α]

end SBM
