import SBM.Separation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology BoundedContinuousFunction

namespace SBM.SelectionUniformSeparationTest

variable {A : Type} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
  [BorelSpace A] (ν : Measure A) [IsFiniteMeasure ν]

/-- The squared observation distance on continuous representatives
with the uniform norm on the compact observation set. -/
noncomputable def observationDistance (p : C(A, ℝ) × C(A, ℝ)) : ℝ :=
  ‖ContinuousMap.toLp 2 ν ℝ p.1 - ContinuousMap.toLp 2 ν ℝ p.2‖ ^ 2

theorem observationDistance_eq (p : C(A, ℝ) × C(A, ℝ)) :
    observationDistance ν p = ∫ x, (p.1 x - p.2 x) ^ 2 ∂ν := by
  rw [observationDistance, ← map_sub, ← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
  simp only [ContinuousMap.sub_apply, RCLike.conj_to_real, pow_two]

/-- A single bounded continuous function on the observation pair space. -/
noncomputable def boundedObservationTest (K : ℝ) (hK : 0 ≤ K) :
    C(A, ℝ) × C(A, ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun p => min (observationDistance ν p) K,
    ((by unfold observationDistance; fun_prop :
      Continuous (observationDistance ν)).min continuous_const)⟩ K (by
    intro p q
    change dist (min (observationDistance ν p) K) (min (observationDistance ν q) K) ≤ K
    rw [Real.dist_eq, abs_le]
    have h (a : C(A, ℝ) × C(A, ℝ)) : 0 ≤ min (observationDistance ν a) K :=
      le_min (sq_nonneg _) hK
    exact ⟨by linarith [min_le_right (observationDistance ν q) K, h p],
      by linarith [min_le_right (observationDistance ν p) K, h q]⟩)

@[simp] theorem boundedObservationTest_apply (K : ℝ) (hK : 0 ≤ K)
    (p : C(A, ℝ) × C(A, ℝ)) :
    boundedObservationTest ν K hK p = min (observationDistance ν p) K := rfl

/-- Spatial Cauchy–Schwarz turns the fourth-power integral of the
difference into a second moment envelope for the squared distance. -/
theorem observationDistance_sq_le (p : C(A, ℝ) × C(A, ℝ)) :
    observationDistance ν p ^ 2 ≤ ν.real univ * ∫ x, (p.1 x - p.2 x) ^ 4 ∂ν := by
  let f : C(A, ℝ) := (p.1 - p.2) ^ 2
  have hf : MemLp f 2 ν := MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (ae_of_all ν f.norm_coe_le_norm)
  have hone : MemLp (fun _ : A => (1 : ℝ)) 2 ν := memLp_const _
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (ae_of_all ν fun x => (show 0 ≤ f x from sq_nonneg _))
    (ae_of_all ν fun _ => zero_le_one) (by simpa using hf) (by simpa using hone)
  have hsq (x : A) : f x ^ (2 : ℝ) = (p.1 x - p.2 x) ^ 4 := by
    rw [Real.rpow_two]
    change ((p.1 x - p.2 x) ^ 2) ^ 2 = _
    ring
  simp only [mul_one, hsq, Real.one_rpow, integral_const, smul_eq_mul, measureReal_def,
    ← Real.sqrt_eq_rpow] at hcs
  rw [observationDistance_eq]
  have hd := pow_le_pow_left₀ (integral_nonneg (fun x => sq_nonneg (p.1 x - p.2 x))) hcs 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg (fun x => by positivity)),
    Real.sq_sqrt ENNReal.toReal_nonneg] at hd
  simpa only [measureReal_def, mul_comm] using hd

/-- The fourth-power comparison used to turn the two marginal
bounds into a bound for the coupled difference. -/
theorem sub_pow_four_le (a b : ℝ) : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have hf : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have hq := pow_le_pow_left₀ (sq_nonneg (a - b)) hf 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

/-- The spatially uniform marginal fourth moments are sufficient for
both integrability and the uniform second moment of the squared
observation distance. The bound allows arbitrary coupling. -/
theorem moment_of_marginal_fourth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → C(A, ℝ)}
    (hm : Measurable (fun p : Ω × A => (U p.1 p.2 - V p.1 p.2) ^ 4))
    {L : ℝ}
    (hU : ∀ x, Integrable (fun p => U p x ^ 4) P ∧ (∫ p, U p x ^ 4 ∂P) ≤ L)
    (hV : ∀ x, Integrable (fun p => V p x ^ 4) P ∧ (∫ p, V p x ^ 4 ∂P) ≤ L) :
    Integrable (fun p => observationDistance ν (U p, V p)) P ∧
      Integrable (fun p => observationDistance ν (U p, V p) ^ 2) P ∧
      (∫ p, observationDistance ν (U p, V p) ^ 2 ∂P) ≤ 16 * (ν.real univ) ^ 2 * L := by
  let f := fun p : Ω × A => (U p.1 p.2 - V p.1 p.2) ^ 4
  let J := fun w => ∫ x, f (w, x) ∂ν
  let d := fun w => observationDistance ν (U w, V w)
  have hf₀ (p : Ω × A) : 0 ≤ f p := by dsimp [f]; positivity
  have hfx (x : A) : Integrable (fun p => f (p, x)) P := by
    refine (((hU x).1.add (hV x).1).const_mul 8).mono'
      (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hf₀ _)]
      exact sub_pow_four_le _ _
  have hfxle (x : A) : (∫ p, f (p, x) ∂P) ≤ 16 * L := by
    have he := integral_mono (hfx x) (((hU x).1.add (hV x).1).const_mul 8)
      (fun p => sub_pow_four_le (U p x) (V p x))
    rw [integral_const_mul] at he
    change _ ≤ 8 * (∫ p, U p x ^ 4 + V p x ^ 4 ∂P) at he
    rw [integral_add (hU x).1 (hV x).1] at he
    linarith only [he, (hU x).2, (hV x).2]
  have hfnorm : (fun x => ∫ p, ‖f (p, x)‖ ∂P) = fun x => ∫ p, f (p, x) ∂P := by
    ext x
    exact integral_congr_ae (ae_of_all _ fun p => Real.norm_of_nonneg (hf₀ (p, x)))
  have hf : Integrable f (P.prod ν) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ hfx, ?_⟩
    rw [hfnorm]
    refine (integrable_const (16 * L)).mono' (hm.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun p => hf₀ (p, x)))]
      exact hfxle x
  have hJ : Integrable J P := hf.integral_prod_left
  have hJ₀ (w : Ω) : 0 ≤ J w := integral_nonneg fun x => hf₀ (w, x)
  have hds (w : Ω) : d w ^ 2 ≤ ν.real univ * J w :=
    observationDistance_sq_le ν (U w, V w)
  have hdi : AEStronglyMeasurable d P := by
    have hmd : Measurable (fun p : Ω × A => (U p.1 p.2 - V p.1 p.2) ^ 2) := by
      have he : (fun p : Ω × A => (U p.1 p.2 - V p.1 p.2) ^ 2) =
          fun p => Real.sqrt (f p) := by
        ext p
        rw [← Real.sqrt_sq (sq_nonneg (U p.1 p.2 - V p.1 p.2))]
        congr 1
        dsimp [f]
        ring
      rw [he]
      exact Real.continuous_sqrt.measurable.comp hm
    have he : d = fun w => ∫ x, (U w x - V w x) ^ 2 ∂ν :=
      funext fun w => observationDistance_eq ν (U w, V w)
    rw [he]
    exact hmd.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hdi₂ : Integrable (fun w => d w ^ 2) P := by
    refine (hJ.const_mul (ν.real univ)).mono' (hdi.pow 2) ?_
    exact ae_of_all _ fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hds w
  have hdi₁ : Integrable d P := by
    refine (hdi₂.add (integrable_const 1)).mono' hdi ?_
    exact ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (show 0 ≤ d w from sq_nonneg _)]
      change d w ≤ d w ^ 2 + 1
      nlinarith [sq_nonneg (d w - 1)]
  refine ⟨hdi₁, hdi₂, ?_⟩
  calc
    _ ≤ ∫ w, ν.real univ * J w ∂P := integral_mono hdi₂ (hJ.const_mul _) hds
    _ = ν.real univ * ∫ x, ∫ w, f (w, x) ∂P ∂ν := by
      rw [integral_const_mul, integral_integral_swap hf]
    _ ≤ ν.real univ * ∫ _ : A, (16 * L) ∂ν :=
      mul_le_mul_of_nonneg_left (integral_mono hf.integral_prod_right
        (integrable_const _) hfxle) measureReal_nonneg
    _ = _ := by rw [integral_const, smul_eq_mul]; ring

/-- The same cutoff works for every approximating law under a
uniform second moment bound. The test is fixed before taking limits
and can be pulled back to any space with continuous observation. -/
theorem uniform_bounded_observation_test
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (observe : C(X, C(A, ℝ) × C(A, ℝ)))
    {P : ℕ → ProbabilityMeasure X} {d C : ℝ}
    (hd : 0 < d) (hC : 0 ≤ C)
    (hi : ∀ n, Integrable (fun p => observationDistance ν (observe p)) (P n : Measure X))
    (hi₂ : ∀ n, Integrable (fun p => observationDistance ν (observe p) ^ 2) (P n : Measure X))
    (hlower : ∀ n, d ≤ ∫ p, observationDistance ν (observe p) ∂(P n : Measure X))
    (hupper : ∀ n, (∫ p, observationDistance ν (observe p) ^ 2 ∂(P n : Measure X)) ≤ C) :
    ∃ K > 0, ∃ T : X →ᵇ ℝ,
      (∀ p, T p = min (observationDistance ν (observe p)) K) ∧
      (∀ n, d / 2 ≤ ∫ p, T p ∂(P n : Measure X)) ∧
      (∀ Q : ProbabilityMeasure X, Tendsto P atTop (𝓝 Q) →
        d / 2 ≤ ∫ p, T p ∂(Q : Measure X)) := by
  let K := 1 + 2 * C / d
  have hK : 0 < K := by dsimp [K]; positivity
  have hratio : C / K ≤ d / 2 := by
    apply (div_le_iff₀ hK).2
    dsimp [K]
    field_simp
    nlinarith
  let T := (boundedObservationTest ν K hK.le).compContinuous observe
  have hT (n : ℕ) : d / 2 ≤ ∫ p, T p ∂(P n : Measure X) := by
    change d / 2 ≤ ∫ p, min (observationDistance ν (observe p)) K ∂(P n : Measure X)
    refine (show d / 2 ≤ d - C / K by linarith).trans ?_
    exact @SBM.expected_truncation_lower_bound X _ (P n : Measure X)
      inferInstance (fun p => observationDistance ν (observe p)) d C K hK (hi n) (hi₂ n)
      (ae_of_all _ fun p => show 0 ≤ observationDistance ν (observe p) from sq_nonneg _)
      (hlower n) (hupper n)
  refine ⟨K, hK, T, fun _ => rfl, hT, ?_⟩
  intro Q hQ
  exact ge_of_tendsto
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ T)
    (Eventually.of_forall hT)

end SBM.SelectionUniformSeparationTest
