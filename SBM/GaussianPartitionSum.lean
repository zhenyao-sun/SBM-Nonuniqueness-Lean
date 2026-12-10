import SBM.GaussianConditionalLaw
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Set Complex MeasurableSpace
open scoped ENNReal

namespace SBM

/-- Temporally ordered Gaussian increments form a Gaussian sum,
independent of the past at the start of the partition. -/
theorem gaussian_partition_sum_law_indep {Ω : Type} [mΩ : MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] (ℱ : Filtration ℝ mΩ)
    (clock : ℕ → ℝ) (hc : Monotone clock) {r : ℝ} (hr : r ≤ clock 0)
    (X : ℕ → Ω → ℝ) (v : ℕ → ℝ) (n : ℕ)
    (hm : ∀ i < n, Measurable[ℱ (clock (i + 1))] (X i))
    (hv : ∀ i < n, 0 ≤ v i)
    (hlaw : ∀ i < n, HasLaw (X i) (gaussianReal 0 (v i).toNNReal) Q)
    (hind : ∀ i < n, Indep ((borel ℝ).comap (X i)) (ℱ (clock i)) Q) :
    let Y : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, X i ω
    HasLaw Y (gaussianReal 0 (∑ i ∈ Finset.range n, v i).toNNReal) Q ∧
      Indep ((borel ℝ).comap Y) (ℱ r) Q := by
  classical
  intro Y
  have hM (k : ℕ) (hk : k ≤ n) :
      Measurable[ℱ (clock k)] (fun ω => ∑ i ∈ Finset.range k, X i ω) := by
    letI : MeasurableSpace Ω := ℱ (clock k)
    apply Finset.measurable_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (hm i (hi'.trans_le hk)).mono (ℱ.mono (hc (Nat.succ_le_of_lt hi'))) le_rfl
  refine gaussian_law_indep_of_setIntegral_phase (ℱ.le r)
    ((hM n le_rfl).mono (ℱ.le _) le_rfl) (Finset.sum_nonneg fun i hi => hv i (Finset.mem_range.mp hi)) ?_
  intro u A hA
  have hA₀ := ℱ.le r A hA
  let Yk (k : ℕ) (ω : Ω) := ∑ i ∈ Finset.range k, X i ω
  let vk (k : ℕ) := ∑ i ∈ Finset.range k, v i
  have hph : Measurable (gaussianPhase u) := by unfold gaussianPhase; fun_prop
  have hstep (k : ℕ) (hk : k ≤ n) :
      (∫ ω in A, gaussianPhase u (Yk k ω) ∂Q) =
        Complex.exp (-(u ^ 2 * vk k / 2 : ℝ)) * (Q.real A : ℂ) := by
    induction k with
    | zero =>
      simp only [Yk, vk, Finset.range_zero, Finset.sum_empty, gaussianPhase, mul_zero,
        zero_div, neg_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
        setIntegral_const, Complex.real_smul, mul_one]
    | succ k ih =>
      have hk' : k < n := lt_of_lt_of_le k.lt_succ_self hk
      let H := A.indicator (fun ω => gaussianPhase u (Yk k ω))
      have hH : Measurable[ℱ (clock k)] H := by
        letI : MeasurableSpace Ω := ℱ (clock k)
        exact (hph.comp (hM k hk'.le)).indicator
          (ℱ.mono (hr.trans (hc (Nat.zero_le _))) A hA)
      have hP : Measurable[(borel ℝ).comap (X k)] (fun ω => gaussianPhase u (X k ω)) :=
        hph.comp (comap_measurable _)
      have hI : IndepFun H (fun ω => gaussianPhase u (X k ω)) Q :=
        indep_of_indep_of_le_right
          (indep_of_indep_of_le_left (hind k hk').symm hH.comap_le) hP.comap_le
      have hx (ω : Ω) : Yk (k + 1) ω = Yk k ω + X k ω := Finset.sum_range_succ _ _
      have heq : A.indicator (fun ω => gaussianPhase u (Yk (k + 1) ω)) =
          fun ω => H ω * gaussianPhase u (X k ω) := by
        funext ω
        by_cases hω : ω ∈ A <;> simp [H, hω, hx, gaussianPhase_add]
      rw [← integral_indicator hA₀, heq,
        hI.integral_fun_mul_eq_mul_integral ((hH.mono (ℱ.le _) le_rfl).aestronglyMeasurable)
          (hph.comp_aemeasurable (hlaw k hk').aemeasurable).aestronglyMeasurable]
      change (∫ ω, H ω ∂Q) * (∫ ω, gaussianPhase u (X k ω) ∂Q) = _
      rw [show (∫ ω, H ω ∂Q) = ∫ ω in A, gaussianPhase u (Yk k ω) ∂Q from integral_indicator hA₀,
        ih hk'.le, show (∫ ω, gaussianPhase u (X k ω) ∂Q) =
          charFun (gaussianReal 0 (v k).toNNReal) u from by
            rw [← (hlaw k hk').map_eq, charFun_apply_real,
              integral_map (hlaw k hk').aemeasurable (by fun_prop)]
            unfold gaussianPhase
            congr with ω
            congr 1
            push_cast
            ring]
      rw [charFun_gaussianReal]
      simp only [ofReal_zero, mul_zero, Real.coe_toNNReal _ (hv k hk'),
        vk, Finset.sum_range_succ]
      rw [mul_right_comm _ (Q.real A : ℂ), ← Complex.exp_add]
      congr 2
      push_cast
      ring
  exact hstep n le_rfl

end SBM
