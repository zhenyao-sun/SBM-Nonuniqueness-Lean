import SBM.SelectionSignedProductPartitions
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace SBM.SelectionSignedProductLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Fourth moments of the individual mesh increments control the second
moment of their entire squared-variation sum. -/
theorem integral_sq_mesh_energy_le {U : ℕ → Ω → ℝ} {l : ℕ}
    (hU : ∀ i < l, Measurable (U i))
    (hi : ∀ i < l, Integrable (fun ω => U i ω^4) P) :
    (∫ ω, (∑ i ∈ range l, U i ω^2)^2 ∂P) ≤
      (l : ℝ) * ∑ i ∈ range l, ∫ ω, U i ω^4 ∂P := by
  have hI : Integrable (fun ω => ∑ i ∈ range l, U i ω^4) P :=
    integrable_finset_sum _ fun i hi' => hi i (mem_range.mp hi')
  have hDom (ω : Ω) : (∑ i ∈ range l, U i ω^2)^2 ≤ (l : ℝ) * ∑ i ∈ range l, U i ω^4 := by
    have h := sq_sum_le_card_mul_sum_sq (s := range l) (f := fun i => U i ω^2)
    have he : (∑ i ∈ range l, (U i ω^2)^2) = ∑ i ∈ range l, U i ω^4 :=
      sum_congr rfl fun i _ => by ring
    rwa [card_range,he] at h
  have hm : Measurable (fun ω => (∑ i ∈ range l, U i ω^2)^2) :=
    (Finset.measurable_sum _ (fun i hi' => (hU i (mem_range.mp hi')).pow_const 2)).pow_const 2
  have hI' : Integrable (fun ω => (∑ i ∈ range l, U i ω^2)^2) P :=
    (hI.const_mul (l : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hDom ω)
  refine (integral_mono hI' (hI.const_mul (l : ℝ)) hDom).trans_eq ?_
  rw [integral_const_mul,integral_finset_sum _ (fun i hi' => hi i (mem_range.mp hi'))]

/-- Dominate the individual Taylor errors by one mesh modulus times the
sum of squared motion and absolute compensator variations. -/
theorem signed_product_mesh_remainder_le {l : ℕ} {K D δ : ℝ}
    (hK : 0 ≤ K) (hδ : δ ≤ D)
    (u a c d : ℕ → ℝ) (hd₀ : ∀ i < l, 0 ≤ d i) (hd : ∀ i < l, d i ≤ δ) :
    (∑ i ∈ range l, Real.exp K * d i *
      ((K*Real.exp (d i)+1)*u i^2+(K+1)*|a i|+|c i|)) ≤
      Real.exp K * δ *
        ((K*Real.exp D+1)*(∑ i ∈ range l, u i^2) +
          (K+1)*(∑ i ∈ range l, |a i|) + ∑ i ∈ range l, |c i|) := by
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hb := hd i (mem_range.mp hi)
  have he := Real.exp_le_exp.mpr (hb.trans hδ)
  have hA : 0 ≤ (K*Real.exp (d i)+1)*u i^2+(K+1)*|a i|+|c i| := by positivity
  have hB : (K*Real.exp (d i)+1)*u i^2+(K+1)*|a i|+|c i| ≤
      (K*Real.exp D+1)*u i^2+(K+1)*|a i|+|c i| :=
    add_le_add_right (add_le_add_right
      (mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left he hK) 1)
        (sq_nonneg _)) _) _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) hB hA
    (mul_nonneg (Real.exp_pos _).le ((hd₀ i (mem_range.mp hi)).trans hb))

/-- A bounded stopped mesh modulus converging to zero almost surely also
converges to zero in mean square. -/
theorem integral_sq_bounded_oscillation_tendsto_zero [IsFiniteMeasure P]
    {δ : ℕ → Ω → ℝ} {D : ℝ}
    (hm : ∀ j, AEStronglyMeasurable (δ j) P)
    (hD : ∀ j, ∀ᵐ ω ∂P, |δ j ω| ≤ D)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun j => δ j ω) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ ω, δ j ω^2 ∂P) atTop (𝓝 0) := by
  have h : Tendsto (fun j => ∫ ω, δ j ω^2 ∂P) atTop
      (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => D^2)
      (Eventually.of_forall fun j => (hm j).pow 2) ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun j => (hD j).mono fun ω hω => by
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (δ j ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    · exact hlim.mono fun ω hω => by simpa using hω.pow 2
  simpa only [integral_zero] using h

/-- On a localized sequence, an oscillation tending to zero in mean square
makes the product remainder vanish whenever the nonnegative total energy
has uniformly bounded second moment. -/
theorem oscillation_times_energy_tendsto_zero {δ E : ℕ → Ω → ℝ}
    (hδ : ∀ j, MemLp (δ j) 2 P) (hE : ∀ j, MemLp (E j) 2 P)
    (hδ₀ : ∀ j, 0 ≤ᵐ[P] δ j) (hE₀ : ∀ j, 0 ≤ᵐ[P] E j)
    {B : ℝ} (hEB : ∀ j, (∫ ω, E j ω^2 ∂P) ≤ B)
    (hlim : Tendsto (fun j => ∫ ω, δ j ω^2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ ω, δ j ω*E j ω ∂P) atTop (𝓝 0) := by
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hS : Tendsto (fun j => Real.sqrt (∫ ω, δ j ω^2 ∂P)*Real.sqrt B) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    simpa only [Real.sqrt_zero,zero_mul] using h.mul_const (Real.sqrt B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS
    (Eventually.of_forall fun j => integral_nonneg_of_ae ?_) (Eventually.of_forall fun j => ?_)
  · filter_upwards [hδ₀ j, hE₀ j] with ω h₁ h₂
    exact mul_nonneg h₁ h₂
  · have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp (hδ₀ j) (hE₀ j)
      (by simpa using hδ j) (by simpa using hE j)
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at h
    simp only [Real.rpow_two] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEB j)) (Real.sqrt_nonneg _))

/-- A vanishing partition error gives equality of the two localized expectations. -/
theorem integral_eq_of_vanishing_partition_error {a b : ℝ} {R : ℕ → ℝ}
    (h : ∀ j, |a-b| ≤ R j) (hR : Tendsto R atTop (𝓝 0)) : a = b := by
  have hb : |a-b| ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hR h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hb (abs_nonneg _)))

/-- A bounded almost-sure mesh modulus and a second-moment bound on
total mesh energy suffice to pass the localized partition estimate to equality. -/
theorem integral_eq_of_bounded_mesh_oscillation [IsFiniteMeasure P]
    {a b D B K : ℝ} {δ E : ℕ → Ω → ℝ}
    (hδ : ∀ j, MemLp (δ j) 2 P) (hE : ∀ j, MemLp (E j) 2 P)
    (hδ₀ : ∀ j, 0 ≤ᵐ[P] δ j) (hE₀ : ∀ j, 0 ≤ᵐ[P] E j)
    (hD : ∀ j, ∀ᵐ ω ∂P, |δ j ω| ≤ D)
    (hEB : ∀ j, (∫ ω, E j ω^2 ∂P) ≤ B)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun j => δ j ω) atTop (𝓝 0))
    (hbound : ∀ j, |a-b| ≤ K * ∫ ω, δ j ω*E j ω ∂P) : a = b := by
  have hδ₂ := integral_sq_bounded_oscillation_tendsto_zero
    (fun j => (hδ j).1) hD hlim
  have h := oscillation_times_energy_tendsto_zero hδ hE hδ₀ hE₀ hEB hδ₂
  exact integral_eq_of_vanishing_partition_error hbound
    (by simpa only [mul_zero] using h.const_mul K)

/-- Remove localization by Fatou for the nonnegative exponential products.
The finite stopped calculation supplies the upper bound on each approximant. -/
theorem signed_product_lintegral_le_of_localized {X Y : ℕ → Ω → ℝ} {x y : Ω → ℝ}
    {C : ℝ≥0∞}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun j => X j ω) atTop (𝓝 (x ω)) ∧
      Tendsto (fun j => Y j ω) atTop (𝓝 (y ω)))
    (hi : ∀ j, Integrable (fun ω => Real.exp (-X j ω)*Y j ω) P)
    (hY : ∀ j, 0 ≤ᵐ[P] Y j)
    (hC : ∀ j, ENNReal.ofReal (∫ ω, Real.exp (-X j ω)*Y j ω ∂P) ≤ C) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-x ω)*y ω) ∂P) ≤ C := by
  let Z (j : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (-X j ω)*Y j ω)
  calc
    _ = ∫⁻ ω, liminf (fun j => Z j ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with ω h
      have hz : Tendsto (fun j => Z j ω) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (-x ω)*y ω))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((Real.continuous_exp.continuousAt.tendsto.comp h.1.neg).mul h.2)
      exact hz.liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, Z j ω ∂P) atTop := lintegral_liminf_le' fun j => (hi j).aemeasurable.ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall fun j => by
      change (∫⁻ ω, ENNReal.ofReal (Real.exp (-X j ω)*Y j ω) ∂P) ≤ C
      rw [← ofReal_integral_eq_lintegral_ofReal (hi j) ((hY j).mono fun ω hω =>
        mul_nonneg (Real.exp_pos _).le hω)]
      exact hC j)

end SBM.SelectionSignedProductLimit
