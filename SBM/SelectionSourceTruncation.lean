import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Set

namespace SBM.SelectionSourceTruncation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The second-moment Markov bound in real-valued probability notation. -/
theorem measureReal_abs_ge_le_secondMoment {Z : Ω → ℝ} {d : ℝ} (hd : 0 < d)
    (hZ : Integrable (fun ω => Z ω ^ 2) μ) :
    μ.real {ω | d ≤ |Z ω|} ≤ (∫ ω, Z ω ^ 2 ∂μ) / d ^ 2 := by
  have hi : Integrable (fun ω => Z ω ^ 2 / d ^ 2) μ := hZ.div_const _
  have hn : ∀ᵐ ω ∂μ, 0 ≤ Z ω ^ 2 / d ^ 2 :=
    ae_of_all _ fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h := hi.measure_le_integral hn (s := {ω | d ≤ |Z ω|}) fun ω hω => by
    apply (le_div_iff₀ (sq_pos_of_pos hd)).2
    rw [one_mul, ← sq_abs (Z ω)]
    exact pow_le_pow_left₀ hd.le hω 2
  have hn' : 0 ≤ ∫ ω, Z ω ^ 2 / d ^ 2 ∂μ := integral_nonneg_of_ae hn
  rw [← integral_div] at ⊢
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hn')

variable [IsFiniteMeasure μ]

/-- Cauchy–Schwarz for the mass lost on a measurable event. -/
theorem integral_event_le_sqrt_moment {J : Ω → ℝ} (hJ : MemLp J 2 μ)
    (hJ₀ : 0 ≤ᵐ[μ] J) {bad : Set Ω} (hb : MeasurableSet bad) :
    (∫ ω in bad, J ω ∂μ) ≤
      Real.sqrt (∫ ω, J ω ^ 2 ∂μ) * Real.sqrt (μ.real bad) := by
  let I : Ω → ℝ := bad.indicator (fun _ => 1)
  have hI : MemLp I 2 μ := memLp_indicator_const _ hb _ (Or.inr (measure_ne_top μ bad))
  have hI₀ : 0 ≤ᵐ[μ] I := ae_of_all _ (indicator_nonneg fun _ _ => zero_le_one)
  have hp : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp hJ₀ hI₀
    (by simpa using hJ) (by simpa using hI)
  have hprod : (fun ω => J ω * I ω) = bad.indicator J := by
    ext ω
    by_cases hω : ω ∈ bad <;> simp [I, hω]
  have hpow : (fun ω => I ω ^ (2 : ℝ)) = I := by
    ext ω
    by_cases hω : ω ∈ bad <;> simp [I, hω]
  rw [hprod, integral_indicator hb, hpow] at h
  have hconst : (∫ ω, I ω ∂μ) = μ.real bad := by
    rw [show I = bad.indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator hb]
    simp
  rw [hconst] at h
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h

omit [IsFiniteMeasure μ] in
/-- A second moment of a Brownian supremum at scale `m` yields the
dimensionless threshold bound. It can also be supplied directly by a
maximal inequality. -/
theorem scaled_threshold_le {Z : Ω → ℝ} {m D B : ℝ}
    (hm : 0 < m) (hD : 0 < D)
    (hZ : Integrable (fun ω => Z ω ^ 2) μ)
    (hB : (∫ ω, Z ω ^ 2 ∂μ) ≤ B * m) :
    μ.real {ω | D * Real.sqrt m ≤ |Z ω|} ≤ B / D ^ 2 := by
  have hs := Real.sqrt_pos.mpr hm
  refine (measureReal_abs_ge_le_secondMoment (mul_pos hD hs) hZ).trans ?_
  refine (div_le_div_of_nonneg_right hB (sq_nonneg _)).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hm.le]
  field_simp [hm.ne', hD.ne']

/-- The early-stop probability from the Brownian maximal estimate and the
second moment of the normalized source. The Brownian term is supplied as
the actual bound on its threshold event under the conditioned law. -/
theorem earlyStop_le {J : Ω → ℝ} {bad brownian : Set Ω} {D B C : ℝ}
    (hD : 0 < D) (hstop : bad ⊆ brownian ∪ {ω | D ≤ J ω})
    (hBrownian : μ.real brownian ≤ B / D ^ 2)
    (hJ : Integrable (fun ω => J ω ^ 2) μ) (hC : (∫ ω, J ω ^ 2 ∂μ) ≤ C) :
    μ.real bad ≤ (B + C) / D ^ 2 := by
  have hsub : {ω | D ≤ J ω} ⊆ {ω | D ≤ |J ω|} :=
    fun ω hω => le_trans hω (le_abs_self (J ω))
  have hsource : μ.real {ω | D ≤ J ω} ≤ C / D ^ 2 :=
    ((measureReal_mono hsub).trans (measureReal_abs_ge_le_secondMoment hD hJ)).trans
      (div_le_div_of_nonneg_right hC (sq_nonneg D))
  calc
    _ ≤ μ.real (brownian ∪ {ω | D ≤ J ω}) := measureReal_mono hstop
    _ ≤ μ.real brownian + μ.real {ω | D ≤ J ω} := measureReal_union_le _ _
    _ ≤ _ := by rw [add_div]; exact add_le_add hBrownian hsource

/-- The error from discarding early stops is bounded by a constant divided
by the threshold. The complement is the full-interval event. -/
theorem truncation_bounds {J : Ω → ℝ} {bad : Set Ω} {D C K : ℝ}
    (hD : 0 < D) (hJ : MemLp J 2 μ) (hJ₀ : 0 ≤ᵐ[μ] J)
    (hb : MeasurableSet bad) (hC : (∫ ω, J ω ^ 2 ∂μ) ≤ C)
    (hK : 0 ≤ K) (hbad : μ.real bad ≤ K / D ^ 2) :
    (∫ ω in bad, J ω ∂μ) ≤ Real.sqrt C * Real.sqrt K / D ∧
    (∫ ω, J ω ∂μ) - Real.sqrt C * Real.sqrt K / D ≤ ∫ ω in badᶜ, J ω ∂μ := by
  have hC₀ : 0 ≤ C := (integral_nonneg fun _ => sq_nonneg _).trans hC
  have hroot : Real.sqrt (K / D ^ 2) = Real.sqrt K / D := by
    rw [Real.sqrt_div hK, Real.sqrt_sq hD.le]
  have htail := (integral_event_le_sqrt_moment hJ hJ₀ hb).trans
    (mul_le_mul (Real.sqrt_le_sqrt hC) (Real.sqrt_le_sqrt hbad)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg C))
  rw [hroot, ← mul_div_assoc] at htail
  have htotal : (∫ ω in bad, J ω ∂μ) + (∫ ω in badᶜ, J ω ∂μ) = ∫ ω, J ω ∂μ :=
    integral_add_compl hb (hJ.integrable (by norm_num))
  exact ⟨htail, by linarith⟩

/-- A positive uniform first moment leaves half its mass when the
threshold is chosen using the explicit Cauchy–Schwarz constant. -/
theorem fullInterval_mass_ge {J : Ω → ℝ} {bad brownian : Set Ω} {D B C c : ℝ}
    (hD : 0 < D) (hB : 0 ≤ B)
    (hJ : MemLp J 2 μ) (hJ₀ : 0 ≤ᵐ[μ] J)
    (hmean : c ≤ ∫ ω, J ω ∂μ) (hC : (∫ ω, J ω ^ 2 ∂μ) ≤ C)
    (hb : MeasurableSet bad) (hstop : bad ⊆ brownian ∪ {ω | D ≤ J ω})
    (hBrownian : μ.real brownian ≤ B / D ^ 2)
    (hlarge : 2 * (Real.sqrt C * Real.sqrt (B + C)) ≤ c * D) :
    c / 2 ≤ ∫ ω in badᶜ, J ω ∂μ := by
  have hC₀ : 0 ≤ C := (integral_nonneg fun _ => sq_nonneg _).trans hC
  have hsq := (memLp_two_iff_integrable_sq hJ.aestronglyMeasurable).mp hJ
  have htail := (truncation_bounds hD hJ hJ₀ hb hC (add_nonneg hB hC₀)
    (earlyStop_le hD hstop hBrownian hsq hC)).2
  have herr : Real.sqrt C * Real.sqrt (B + C) / D ≤ c / 2 := by
    apply (div_le_iff₀ hD).2
    linarith
  linarith

/-- One threshold can be fixed uniformly from the first and second
moment constants and the Brownian maximal bound. -/
theorem exists_truncation_threshold {c : ℝ} (hc : 0 < c) (B C : ℝ) :
    ∃ D : ℝ, 0 < D ∧ 2 * (Real.sqrt C * Real.sqrt (B + C)) ≤ c * D := by
  refine ⟨max 1 (2 * (Real.sqrt C * Real.sqrt (B + C)) / c),
    zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  rw [mul_comm c]
  exact (div_le_iff₀ hc).1 (le_max_right _ _)

end SBM.SelectionSourceTruncation
