import SBM.CanonicalSelectedMacrobox
import SBM.RegularizedRandomSelectedScreen

open MeasureTheory ProbabilityTheory Set Filter Finset
open SBM.SelectionSampler SBM.SelectionInitialScreens SBM.SelectionPacking SBM.SelectionScreenInitialEnvelope

namespace SBM

variable {Seed : Type} [MeasurableSpace Seed] {ν : Measure Seed} [IsProbabilityMeasure ν]

/-- At every deterministic positive-time site, the raw canonical
reference on the completed sampling space is nonnegative almost surely. -/
theorem canonical_regularized_reference_nonnegative {η : ℝ} (hη : 0 < η)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∀ᵐ ω ∂auxiliaryMeasure gaussianNoiseMeasure ν,
      0 ≤ canonicalRegularizedTent hη (auxiliaryFst ω) t x := by
  obtain ⟨hu, _, hMom, hMild, _⟩ := canonicalRegularizedTent_spec hη
  exact (measurePreserving_auxiliary_fst (P := gaussianNoiseMeasure) (ν := ν)).quasiMeasurePreserving.ae
    (canonicalWhiteNoise.ae_nonnegative_tent_reference hη _ hu
      (fun T => let ⟨L,_,hL⟩ := hMom T; ⟨L,hL⟩) hMild ht x)

set_option maxHeartbeats 2300000 in
/-- The canonical unforced field has the uniform selected terminal
Gaussian prefix bound at its actual start-measurable center. -/
theorem canonical_selected_unforced_prefix {η : ℝ} (hη : 0 < η) {a : ℝ} (ha : 0 < a)
    (N : ℕ) {E : Set (AuxiliarySample gaussianNoiseMeasure ν)}
    (hE : MeasurableSet[(gaussianNoiseBasis.withAuxiliary ν).filtration a] E)
    (hEP : auxiliaryMeasure gaussianNoiseMeasure ν E ≠ 0)
    {X : AuxiliarySample gaussianNoiseMeasure ν → ℝ}
    (hX : Measurable[(gaussianNoiseBasis.withAuxiliary ν).filtration a] X)
    {R : ℝ} (hRX : ∀ ω, |X ω| ≤ R)
    {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcmp : (2 * β) * (1 + 2 * α) ≤ α) (hC : 0 ≤ C)
    (hStart : ∀ᵐ ω ∂(auxiliaryMeasure gaussianNoiseMeasure ν)[|E], ∀ k ≤ N,
      (∑ j ∈ range (k+1), rowGaussianAverage β (dyadicRadius j)
        (canonicalRegularizedTent hη (auxiliaryFst ω) a) (X ω)) ≤ C * ((k : ℝ) + 1)) :
    let t := a + dyadicRadius N
    let Q := (auxiliaryMeasure gaussianNoiseMeasure ν)[|E]
    let Y := fun ω => prefixScreen N (fun j => fieldDyadicScreen (2*α) (X ω) j
      (canonicalRegularizedTent hη (auxiliaryFst ω) t))
    let C' := Real.exp (2 * β) * C
    Integrable Y Q ∧ (∫ ω, Y ω ∂Q) ≤ Real.exp (2 * α) *
      (C' + Real.sqrt C' / (1 - (Real.sqrt 2)⁻¹)) ∧ 0 ≤ᵐ[Q] Y := by
  intro t Q Y C'
  let P := auxiliaryMeasure gaussianNoiseMeasure ν
  let Ω := AuxiliarySample gaussianNoiseMeasure ν
  let F := gaussianNoiseBasis.withAuxiliary ν
  let W := canonicalWhiteNoise.withAuxiliary ν
  let u : Field Ω := canonicalRegularizedTent hη ∘ auxiliaryFst
  let v : Field Ω := fun ω r x => max (u ω r x) 0
  obtain ⟨hv, hzero, hMom, hMild⟩ := canonical_regularized_clipped_spec (ν := ν) hη
  let U : PrescribedRegularizedMildOn W η t tent (fun _ _ _ => 0) v :=
    { predictable := hv
      initial := fun x => ae_of_all _ fun ω => hzero ω x
      moments := by
        obtain ⟨B, hB, hM⟩ := hMom t
        exact ⟨B,hB,fun r hr x => hM (r,x) hr.2⟩
      mild := fun r hr x => by
        obtain ⟨g, hg, he⟩ := hMild r hr.1 x
        exact ⟨g,hg,by simpa only [driftConvolution, mul_zero, integral_zero, add_zero] using he⟩ }
  have hTent : Integrable tent := continuous_tent.integrable_of_hasCompactSupport tent_hasCompactSupport
  have hVm := hv.mono F.predictable_le le_rfl
  have hSpatial (r : ℝ) (hr : r ∈ Icc a t) : ∀ᵐ ω ∂Q, Integrable (v ω r) :=
    (cond_absolutelyContinuous (μ := P) (s := E)).ae_le
      (W.integrable_unforced_mild_spatial_slice (ha.trans_le hr.1) hTent v
        (hVm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
        (fun _ => ae_of_all _ fun _ => le_max_right _ _) (hMild r (ha.trans_le hr.1))).prod_right_ae
  have hVstart : ∀ᵐ ω ∂Q, prefixScreen N (fun j => fieldDyadicScreen β (X ω) j (v ω a)) ≤ C :=
    hStart.mono fun ω hω => (prefixScreen_le_iff _ _ _).2 (fun k hk => by
      simpa only [fieldDyadicScreen, gaussianTest, mul_assoc, integral_const_mul,
        v, u, Function.comp_apply, rowGaussianAverage] using hω k hk)
  have hScr := U.selected_unforced_random_gaussian_prefix hη.le ha N le_rfl
      continuous_tent.measurable hTent measurable_const (integrable_zero _ _ _)
      (fun _ _ _ _ => rfl) hE hEP hα hβ hcmp hC hX hRX
      (fun _ _ => ae_of_all _ fun _ _ => le_max_right _ _) hSpatial hVstart
  have ht : 0 < t := add_pos ha (Real.rpow_pos_of_pos (by norm_num) _)
  have hU₀ (x : ℝ) : ∀ᵐ ω ∂Q, 0 ≤ u ω t x :=
    (cond_absolutelyContinuous (μ := P) (s := E)).ae_le
      (canonical_regularized_reference_nonnegative hη ht x)
  have hu := (canonicalRegularizedTent_spec hη).1
  have hUm : Measurable (fun p : Ω × ℝ => u p.1 t p.2) :=
    (hu.mono gaussianNoiseBasis.predictable_le le_rfl).comp
      ((measurePreserving_auxiliary_fst.measurable.comp measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd))
  have hUset : MeasurableSet {p : Ω × ℝ | 0 ≤ u p.1 t p.2} := measurableSet_le measurable_const hUm
  have hUZ : ∀ᵐ ω ∂Q, ∀ᵐ x : ℝ, 0 ≤ u ω t x :=
    (Measure.ae_ae_comm hUset).2 (ae_of_all _ hU₀)
  let Y' (ω : Ω) := prefixScreen N (fun j => fieldDyadicScreen (2*α) (X ω) j (v ω t))
  have hEq : Y' =ᵐ[Q] Y := by
    filter_upwards [hUZ] with ω hw
    have he : (fun j => fieldDyadicScreen (2*α) (X ω) j (v ω t)) =
        fun j => fieldDyadicScreen (2*α) (X ω) j (u ω t) := by
      funext j
      apply integral_congr_ae
      have hw' : ∀ᵐ x : ℝ, 0 ≤ u ω t x := hw
      exact hw'.mono fun x hx => congrArg (gaussianTest (2*α) (dyadicRadius j) (X ω) x * ·) (max_eq_left hx)
    exact congrArg (prefixScreen N) he
  refine ⟨hScr.1.congr hEq, (integral_congr_ae hEq.symm).trans_le hScr.2, ?_⟩
  filter_upwards [hEq] with ω hw
  rw [← hw]
  have h0 : 0 ≤ fieldDyadicScreen (2*α) (X ω) 0 (v ω t) :=
    integral_nonneg fun x => mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _)) (Real.exp_nonneg _))
      (le_max_right _ _)
  refine h0.trans ?_
  simpa only [Y', prefixScreen, Nat.zero_add, sum_range_one, Nat.cast_zero, zero_add, div_one] using
    (Finset.le_sup' (f := fun k => (∑ j ∈ range (k+1), fieldDyadicScreen (2*α)
      (X ω) j (v ω t)) / ((k : ℝ) + 1)) (show 0 ∈ range (N+1) from by simp))

end SBM
