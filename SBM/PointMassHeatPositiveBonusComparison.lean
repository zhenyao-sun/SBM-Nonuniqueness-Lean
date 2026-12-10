import SBM.PointMassHeatKernelMeasurability

open MeasureTheory Set
open scoped Nat

namespace SBM

/-- Monotonicity of every time-ordered heat insertion for nonnegative
bounded multiplication coefficients on a slab. -/
theorem pointMassHeatTerm_mono_bonus {A D : ℝ × ℝ → ℝ}
    (hA : Measurable A) (hD : Measurable D) {a T B : ℝ} (hB : 0 ≤ B)
    (hAD : ∀ r ∈ Ioo a T, ∀ z, 0 ≤ A (r, z) ∧ A (r, z) ≤ D (r, z) ∧ D (r, z) ≤ B)
    (n : ℕ) {s : ℝ} (hs : s ∈ Ioc a T) (y x : ℝ) :
    pointMassHeatTerm A a y n s x ∈ Icc 0 (pointMassHeatTerm D a y n s x) := by
  induction n generalizing s x with
  | zero => exact ⟨heatKernel_nonneg _ _, le_rfl⟩
  | succ n ih =>
    let f (p : ℝ × ℝ) := A p * pointMassHeatTerm A a y n p.1 p.2
    let g (p : ℝ × ℝ) := D p * pointMassHeatTerm D a y n p.1 p.2
    have harg : Measurable (fun p : ℝ × ℝ => (p.1, p.2, y)) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    have hfm : Measurable f := hA.mul ((measurable_pointMassHeatTerm_joint hA a n).comp harg)
    have hgm : Measurable g := hD.mul ((measurable_pointMassHeatTerm_joint hD a n).comp harg)
    have hA' (r : ℝ) (hr : r ∈ Ioo a T) (z : ℝ) : |A (r, z)| ≤ B := by
      obtain ⟨h₀, h₁, h₂⟩ := hAD r hr z
      rw [abs_of_nonneg h₀]
      exact h₁.trans h₂
    have hD' (r : ℝ) (hr : r ∈ Ioo a T) (z : ℝ) : |D (r, z)| ≤ B := by
      obtain ⟨h₀, h₁, h₂⟩ := hAD r hr z
      rw [abs_of_nonneg (h₀.trans h₁)]
      exact h₂
    let b (r : ℝ) := B * ((B * (r - a)) ^ n / (n ! : ℝ))
    have hb : IntegrableOn b (Ioo a s) := by
      have hc : Continuous b := by dsimp [b]; fun_prop
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have he (r : ℝ) (hr : r ∈ Ioo a s) (z : ℝ) : |f (r, z)| ≤ b r * heatKernel (r - a) (z - y) := by
      change |A (r, z) * pointMassHeatTerm A a y n r z| ≤ _
      dsimp only [b]
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hA' r ⟨hr.1, hr.2.trans_le hs.2⟩ z)
        (abs_pointMassHeatTerm_le hA hB hA' n ⟨hr.1, hr.2.le.trans hs.2⟩ z) (abs_nonneg _) hB
    have hf (r : ℝ) (hr : r ∈ Ioo a s) (z : ℝ) : |g (r, z)| ≤ b r * heatKernel (r - a) (z - y) := by
      change |D (r, z) * pointMassHeatTerm D a y n r z| ≤ _
      dsimp only [b]
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hD' r ⟨hr.1, hr.2.trans_le hs.2⟩ z)
        (abs_pointMassHeatTerm_le hD hB hD' n ⟨hr.1, hr.2.le.trans hs.2⟩ z) (abs_nonneg _) hB
    have hpos (r : ℝ) (hr : r ∈ Ioo a s) (z : ℝ) : f (r, z) ∈ Icc 0 (g (r, z)) := by
      obtain ⟨h₀, h₁, _⟩ := hAD r ⟨hr.1, hr.2.trans_le hs.2⟩ z
      have hh := ih ⟨hr.1, hr.2.le.trans hs.2⟩ z
      exact ⟨mul_nonneg h₀ hh.1, mul_le_mul h₁ hh.2 hh.1 (h₀.trans h₁)⟩
    have hi := pointMassHeat_source_integrable hfm hb he x
    have hj := pointMassHeat_source_integrable hgm hb hf x
    change heatDuhamel f a s x ∈ Icc 0 (heatDuhamel g a s x)
    unfold heatDuhamel
    refine ⟨setIntegral_nonneg measurableSet_Ioo (fun r hr => ?_),
      setIntegral_mono_on hi.2.1 hj.2.1 measurableSet_Ioo (fun r hr => ?_)⟩
    · rw [heatFlow, if_pos (sub_pos.mpr hr.2)]
      exact integral_nonneg fun z => mul_nonneg (heatKernel_nonneg _ _) (hpos r hr z).1
    · rw [heatFlow, if_pos (sub_pos.mpr hr.2), heatFlow, if_pos (sub_pos.mpr hr.2)]
      exact integral_mono (hi.1 r hr).1 (hj.1 r hr).1
        (fun z => mul_le_mul_of_nonneg_left (hpos r hr z).2 (heatKernel_nonneg _ _))

/-- Monotonicity of the summed positive-insertion physical Dyson kernel. -/
theorem pointMassHeatSeries_mono_bonus {A D : ℝ × ℝ → ℝ}
    (hA : Measurable A) (hD : Measurable D) {a T B : ℝ} (hB : 0 ≤ B)
    (hAD : ∀ r ∈ Ioo a T, ∀ z, 0 ≤ A (r, z) ∧ A (r, z) ≤ D (r, z) ∧ D (r, z) ≤ B)
    {s : ℝ} (hs : s ∈ Ioc a T) (y x : ℝ) :
    pointMassHeatSeries A a y s x ∈ Icc 0 (pointMassHeatSeries D a y s x) := by
  have hsum {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
      (hb : ∀ r ∈ Ioo a T, ∀ z, |J (r, z)| ≤ B) :
      Summable (fun n => pointMassHeatTerm J a y n s x) :=
    ((Real.summable_pow_div_factorial (B * (s - a))).mul_right
      (heatKernel (s - a) (x - y))).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs]
      exact abs_pointMassHeatTerm_le hJ hB hb n hs x
  have hA' := hsum hA (fun r hr z => by
    obtain ⟨h₀, h₁, h₂⟩ := hAD r hr z
    rw [abs_of_nonneg h₀]
    exact h₁.trans h₂)
  have hD' := hsum hD (fun r hr z => by
    obtain ⟨h₀, h₁, h₂⟩ := hAD r hr z
    rw [abs_of_nonneg (h₀.trans h₁)]
    exact h₂)
  refine ⟨tsum_nonneg fun n => (pointMassHeatTerm_mono_bonus hA hD hB hAD n hs y x).1, ?_⟩
  exact hA'.tsum_le_tsum (fun n => (pointMassHeatTerm_mono_bonus hA hD hB hAD n hs y x).2) hD'

end SBM
