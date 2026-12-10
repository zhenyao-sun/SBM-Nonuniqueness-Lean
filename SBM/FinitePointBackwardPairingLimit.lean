import SBM.FinitePointBackwardTests
import SBM.SelectionTerminalAtomLimit

open MeasureTheory Set Filter Topology
open SBM.SelectionFinitePointMild SBM.SelectionLimit SBM.SelectionTerminalAtomLimit
open SBM.SelectionTwoTimeLaplace

namespace SBM

variable {ι : Type*} [Fintype ι]

/-- At positive lag, all the Gaussian regularizations have a common
integrable envelope against profiles of weight strictly below one. -/
theorem IsFinitePointLimit.tendsto_tested_regularization {m z : ι → ℝ}
    (hm : ∀ i, 0 ≤ m i) {u : ℝ × ℝ → ℝ} (hu : IsFinitePointLimit m z u)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {U : ℕ → ℝ × ℝ → ℝ} (hU : ∀ n, IsRegularizedFinitePoints m z (ε n) (U n))
    {r : ℝ} (hr : 0 < r) {v : ℝ → ℝ} (hv : Measurable v)
    {B : ℝ} (hb : ∀ x, |v x| ≤ B * Real.exp (|x| / 2)) :
    Tendsto (fun n => ∫ x, U n (r, x) * v x) atTop (𝓝 (∫ x, u (r, x) * v x)) := by
  let D := ∑ i, m i * (heatKernel r 0 * Real.exp ((r + 1) / 2 + |z i|))
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hm i) (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_nonneg _))
  have hi : Integrable (fun x : ℝ => (D * B) * Real.exp (-(|x| / 2))) := by
    have h := integrable_exp_neg_abs_real.comp_mul_left' (R := (1 / 2 : ℝ)) (by norm_num)
    apply Integrable.const_mul _ (D * B)
    convert h using 1
    funext x
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring_nf
  apply tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun n =>
    (((hU n).1.comp (measurable_const.prodMk measurable_id)).mul hv).aestronglyMeasurable) _ hi
    (ae_of_all _ fun x => (hu.tendsto_of_sequence hε hε₀ hU hr x).mul_const (v x))
  filter_upwards [hε₀.eventually_lt_const zero_lt_one] with n hn
  refine ae_of_all _ fun x => ?_
  obtain ⟨hU₀, hUF, _⟩ := (hU n).2 r hr.le x
  have hF : finiteHeat m z (r + ε n) x ≤ D * Real.exp (-|x|) := by
    unfold finiteHeat D
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left
        ((heatKernel_sub_exp_envelope (show 0 < r + ε n by linarith [hε n]) (z i) x).trans ?_) (hm i)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (heatKernel_zero_antitone hr (by linarith [hε n]))
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (heatKernel_nonneg _ _))
        (Real.exp_nonneg _)
  change ‖U n (r, x) * v x‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hU₀]
  refine (mul_le_mul (hUF.trans hF) (hb x) (abs_nonneg _) (mul_nonneg hD (Real.exp_nonneg _))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

/-- At terminal time Gaussian-smoothed atoms test the actual point values
of a nonnegative weighted continuous profile. -/
theorem finiteHeat_pairing_tendsto_atoms (m z : ι → ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (w : WeightedProfile) :
    Tendsto (fun n => ∫ x, finiteHeat m z (ε n) x * fieldValue w x) atTop
      (𝓝 (∑ i, m i * fieldValue w (z i))) := by
  have hRep (n : ℕ) :
      (∫ x, finiteHeat m z (ε n) x * fieldValue w x) =
        ∑ i, m i * ∫ x, heatKernel (ε n) (x - z i) * fieldValue w x := by
    simp only [finiteHeat, Finset.sum_mul, mul_assoc]
    rw [integral_finset_sum]
    · simp only [integral_const_mul]
    · intro i _
      have hs : ∀ x : ℝ, heatKernel (ε n) (z i - x) = heatKernel (ε n) (x - z i) := by
        intro x
        rw [← heatKernel_neg (ε n) (z i - x), neg_sub]
      exact (by simpa only [hs] using integrable_heatKernel_fieldValue w (hε n) (z i) :
        Integrable (fun x => heatKernel (ε n) (x - z i) * fieldValue w x)).const_mul (m i)
  simp_rw [hRep]
  exact tendsto_finset_sum _ fun i _ =>
    (heat_pairing_tendsto_atom hε hε₀ (W := fun _ => w) tendsto_const_nhds (z i)).const_mul (m i)

end SBM
