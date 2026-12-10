import SBM.KilledHeatComparison

open MeasureTheory Set

namespace SBM

/-- The bounded mild evolution with nonnegative killing lies between the
free heat evolution and its exponentially damped version. The lower bound
uses the uniform upper bound on the killing on the stated time slab. -/
theorem mildHeat_killing_sandwich {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ y, 0 ≤ f y)
    {u c : ℝ × ℝ → ℝ} (hu : Measurable u) (hc : Measurable c) {a T M B K : ℝ}
    (haT : a ≤ T) (hK : 0 < K) (hM : ∀ y, |f y| ≤ M)
    (hB : ∀ v ∈ Icc a T, ∀ y, |u (v, y)| ≤ B)
    (hC : ∀ v ∈ Ioo a T, ∀ y, c (v, y) ∈ Icc 0 K)
    (hEq : ∀ v ∈ Icc a T, ∀ x,
      u (v, x) = heatFlow f (v - a) x + heatDuhamel (fun p => -(c p * u p)) a v x) :
    ∀ s ∈ Icc a T, ∀ x,
      Real.exp (K * (a - s)) * heatFlow f (s - a) x ≤ u (s, x) ∧
        u (s, x) ≤ heatFlow f (s - a) x := by
  let g : ℝ × ℝ → ℝ := fun p => -(c p * u p)
  have hg : Measurable g := (hc.mul hu).neg
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB a ⟨le_rfl, haT⟩ 0)
  have hN (r : ℝ) (hr : r ∈ Ioo a T) (x : ℝ) : |g (r, x)| ≤ K * B := by
    dsimp only [g]
    rw [abs_neg, abs_mul, abs_of_nonneg (hC r hr x).1]
    exact mul_le_mul (hC r hr x).2 (hB r ⟨hr.1.le, hr.2.le⟩ x) (abs_nonneg _) hK.le
  have hsmall : K * ((1 - Real.exp (K * (a - T))) / K) < 1 := by
    calc
      _ = 1 - Real.exp (K * (a - T)) := by field_simp [hK.ne']
      _ < _ := by linarith [Real.exp_pos (K * (a - T))]
  have hU₀ := mildHeat_nonneg_of_dampedKilling hf hf₀ hu hg (c := c) haT hK hK.le
    (mul_nonneg hK.le hB₀) hsmall hM hB hN hEq
    (fun r hr y => ⟨sub_nonneg.mpr (hC r hr y).2, sub_le_self _ (hC r hr y).1⟩)
    (fun _ _ _ => le_rfl)
  intro s hs x
  constructor
  · rw [mildHeat_expDamping hf hg hu hs.1 hK.le (mul_nonneg hK.le hB₀) hM
      (fun r hr => hN r ⟨hr.1, hr.2.trans_le hs.2⟩)
      (fun r hr => hB r ⟨hr.1, hr.2.trans hs.2⟩)
      (fun r hr => hEq r ⟨hr.1, hr.2.trans hs.2⟩) x]
    apply le_add_of_nonneg_right
    apply setIntegral_nonneg measurableSet_Ioo
    intro r hr
    apply mul_nonneg (Real.exp_pos _).le
    apply heatFlow_nonneg_of_nonneg
    intro y
    have hr' : r ∈ Ioo a T := ⟨hr.1, hr.2.trans_le hs.2⟩
    have hm := mul_nonneg (sub_nonneg.mpr (hC r hr' y).2)
      (hU₀ r ⟨hr'.1.le, hr'.2.le⟩ y)
    dsimp only [g]
    nlinarith
  · have h := abs_mildHeat_killing_le_heatFlow hf hu hc haT hK hM hB hC hEq s hs x
    simpa only [abs_of_nonneg (hU₀ s hs x), abs_of_nonneg (hf₀ _)] using h

end SBM
