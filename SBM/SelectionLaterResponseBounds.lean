import SBM.SelectionFiniteSeparationTest
import SBM.Coefficient

open MeasureTheory Set Filter
open scoped Topology

namespace SBM.SelectionLaterResponseBounds

open SBM

/-- The deterministic comparison and bracket estimates for the
four-field domination in the later-response argument. -/
theorem later_comparison_bounds {η X Y Xt Yt Xhat Yhat : ℝ}
    (hη : 0 ≤ η) (hXt : 0 ≤ Xt) (hY : 0 ≤ Y)
    (hXX : X ≤ Xhat) (hXXt : Xt ≤ Xhat)
    (hYY : Y ≤ Yhat) (hYYt : Yt ≤ Yhat) :
    let D := (Xhat - Xt) + (Yhat - Y)
    let k := (regularizedCoeff η Xhat - regularizedCoeff η Xt) +
      (regularizedCoeff η Yhat - regularizedCoeff η Y)
    0 ≤ D ∧ X - Y - D ≤ Xt - Yt ∧ 0 ≤ k ∧ k ^ 2 ≤ 2 * D := by
  have hmono : Monotone (regularizedCoeff η) := by
    intro a b hab
    unfold regularizedCoeff
    exact sub_le_sub_right (Real.sqrt_le_sqrt (add_le_add_right (max_le_max_right 0 hab) _)) _
  have hX := regularizedCoeff_sq_sub_le hη (hXt.trans hXXt) hXt
  have hY' := regularizedCoeff_sq_sub_le hη (hY.trans hYY) hY
  rw [abs_of_nonneg (sub_nonneg.mpr hXXt)] at hX
  rw [abs_of_nonneg (sub_nonneg.mpr hYY)] at hY'
  dsimp only
  refine ⟨by linarith, by linarith, add_nonneg (sub_nonneg.mpr (hmono hXXt))
    (sub_nonneg.mpr (hmono hYY)), ?_⟩
  nlinarith [sq_nonneg ((regularizedCoeff η Xhat - regularizedCoeff η Xt) -
    (regularizedCoeff η Yhat - regularizedCoeff η Y))]

/-- The cutoff deficit is bounded by the probability of the stopped
event's complement plus the spatial tail under the size-biased law. -/
theorem cutoff_deficit_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E T : Set Ω} (hE : MeasurableSet E) (hT : MeasurableSet T)
    {χ : Ω → ℝ} (hχi : Integrable χ μ)
    (hχ₀ : ∀ ω, 0 ≤ χ ω) (hχ₁ : ∀ ω ∉ T, χ ω = 1) :
    1 - (∫ ω in E, χ ω ∂μ) ≤ μ.real Eᶜ + μ.real T := by
  let A := E \ T
  have hA : MeasurableSet A := hE.diff hT
  have hAi : (∫ ω in A, χ ω ∂μ) = μ.real A := by
    calc
      _ = ∫ _ω in A, (1 : ℝ) ∂μ :=
        integral_congr_ae ((ae_restrict_mem hA).mono fun _ h => hχ₁ _ h.2)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have hle : μ.real A ≤ ∫ ω in E, χ ω ∂μ := by
    rw [← hAi]
    exact setIntegral_mono_set hχi.integrableOn (ae_of_all _ hχ₀) (diff_subset.eventuallyLE)
  have hdiff := le_measureReal_diff (μ := μ) (s₁ := E) (s₂ := T)
  have hcompl := measureReal_add_measureReal_compl (μ := μ) hE
  rw [measureReal_univ_eq_one] at hcompl
  change μ.real E - μ.real T ≤ μ.real A at hdiff
  linarith

/-- Gaussian-convolution localization only needs this union of the two
increment tails. It applies under any joint law. -/
theorem addition_tail_probability_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (A B : Ω → ℝ) (r : ℝ) :
    μ.real {ω | r < |A ω + B ω|} ≤
      μ.real {ω | r / 2 < |A ω|} + μ.real {ω | r / 2 < |B ω|} := by
  have hsub : {ω | r < |A ω + B ω|} ⊆ {ω | r / 2 < |A ω|} ∪ {ω | r / 2 < |B ω|} := by
    intro ω hω
    by_contra hn
    change ¬(r / 2 < |A ω| ∨ r / 2 < |B ω|) at hn
    change r < |A ω + B ω| at hω
    obtain ⟨ha, hb⟩ := not_or.mp hn
    linarith [abs_add_le (A ω) (B ω)]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Once the growth, spatial localization, and interior estimates are
available, the remaining budget yields the required positive test
response without an extra stochastic assertion. -/
theorem later_response_from_losses {M₀ a m q cg ct cd R : ℝ}
    (hM : a * m ≤ M₀) (hM₀ : 0 ≤ M₀)
    (hbudget : cg + ct + cd ≤ 1 / 2)
    (hcut : 1 - (cg + ct) ≤ q)
    (hresponse : M₀ * q - M₀ * cd ≤ R) :
    a * m / 2 ≤ R := by
  have hq : 1 / 2 ≤ q - cd := by linarith
  calc
    _ ≤ M₀ / 2 := by linarith
    _ ≤ M₀ * (q - cd) := by
      simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hq hM₀
    _ ≤ _ := by linarith [hresponse]

/-- A single positive observation window makes both deterministic
error terms small, uniformly over all steps smaller than the window. -/
theorem exists_response_window {γ ω a C D : ℝ}
    (hγ : 0 < γ) (hω : 0 < ω) (ha : 0 < a) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 < H ∧ H < 1 / 3 ∧ ∀ m t : ℝ, 0 < m → m < H → H ≤ t → t ≤ 2 * H →
      1 / 10 + C * Real.exp (-a * (m + t) ^ (-γ)) + D * (m + t) ^ ω ≤ 1 / 2 := by
  let f := fun h : ℝ => (C / a) * h ^ γ + D * h ^ ω
  have hf : Continuous f :=
    (continuous_const.mul (Real.continuous_rpow_const hγ.le)).add
      (continuous_const.mul (Real.continuous_rpow_const hω.le))
  have hf₀ : f 0 = 0 := by simp [f, Real.zero_rpow hγ.ne', Real.zero_rpow hω.ne']
  have hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), f h < 2 / 5 :=
    (hf.tendsto 0) (isOpen_Iio.mem_nhds (by rw [hf₀]; norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hsmall
  let H := min (1 / 6 : ℝ) (δ / 4)
  have hH₀ : 0 < H := lt_min (by norm_num) (by positivity)
  have hHδ : H ≤ δ / 4 := min_le_right _ _
  refine ⟨H, hH₀, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro m t hm hmH htH ht
  let h := m + t
  have hh : 0 < h := add_pos hm (hH₀.trans_le htH)
  have hδ' : h < δ := by dsimp [h]; linarith
  have hhsmall : f h < 2 / 5 := hball (by simpa [Real.dist_eq, abs_of_pos hh] using hδ')
  have hp : 0 < a * (h ^ γ)⁻¹ := mul_pos ha (inv_pos.mpr (Real.rpow_pos_of_pos hh _))
  have hExp : Real.exp (-a * h ^ (-γ)) ≤ h ^ γ / a := by
    rw [Real.rpow_neg hh.le, neg_mul, Real.exp_neg]
    have he : a * (h ^ γ)⁻¹ ≤ Real.exp (a * (h ^ γ)⁻¹) :=
      le_trans (le_add_of_nonneg_right zero_le_one) (by linarith [Real.add_one_le_exp (a * (h ^ γ)⁻¹)])
    calc
      _ ≤ (a * (h ^ γ)⁻¹)⁻¹ := inv_anti₀ hp he
      _ = _ := by rw [mul_inv_rev, inv_inv, div_eq_mul_inv]
  have hCE := mul_le_mul_of_nonneg_left hExp hC
  have hprec : C * (h ^ γ / a) + D * h ^ ω < 2 / 5 := by
    simpa only [f, div_eq_mul_inv, mul_assoc, mul_comm a⁻¹] using hhsmall
  change 1 / 10 + C * Real.exp (-a * h ^ (-γ)) + D * h ^ ω ≤ 1 / 2
  linarith only [hCE, hprec]

/-- On survival the mass is above the stopping threshold. Integrating
the nonnegative mass gives the required linear bound in the step size. -/
theorem survival_probability_from_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : Set Ω} {M : Ω → ℝ} (hMi : Integrable M μ)
    (hM₀ : 0 ≤ᵐ[μ] M) {c H κ a m : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hstop : ∀ ω ∈ E, c * H ^ (1 + κ) < M ω)
    (hmean : (∫ ω, M ω ∂μ) ≤ a * m) :
    μ.real E ≤ (a / (c * H ^ (1 + κ))) * m := by
  have hd : 0 < c * H ^ (1 + κ) := mul_pos hc (Real.rpow_pos_of_pos hH _)
  calc
    _ ≤ μ.real {ω | c * H ^ (1 + κ) < M ω} := measureReal_mono hstop
    _ ≤ (∫ ω, M ω ∂μ) / (c * H ^ (1 + κ)) :=
      SelectionGoodInitialEvent.markov_loss hMi hM₀ hd
    _ ≤ (a * m) / (c * H ^ (1 + κ)) := div_le_div_of_nonneg_right hmean hd.le
    _ = _ := by ring

end SBM.SelectionLaterResponseBounds
