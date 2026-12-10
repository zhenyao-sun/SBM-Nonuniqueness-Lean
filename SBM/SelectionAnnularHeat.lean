import SBM.SelectionScreenedVariance

open MeasureTheory Set

namespace SBM.SelectionAnnularHeat

open SBM SBM.SelectionScreenedVariance

/-- A bounded terminal test whose nonzero set is separated from the
starting point has a Gaussian backward heat bound, including lag zero. -/
theorem heatFlow_le_of_separation {f : ℝ → ℝ}
    (hf₀ : ∀ z, 0 ≤ f z) (hf₁ : ∀ z, f z ≤ 1)
    {r h v x : ℝ} (hr : 0 < r) (hv : v ≤ h)
    (hs : ∀ z, f z ≠ 0 → r ≤ |x - z|) :
    heatFlow f v x ≤ Real.sqrt 2 * Real.exp (-(r ^ 2) / (4 * h)) := by
  by_cases hv₀ : 0 < v
  · let A := {z : ℝ | r ≤ |x - z|}
    have hA : MeasurableSet A := measurableSet_le measurable_const
      ((measurable_const.sub measurable_id).abs)
    rw [heatFlow, if_pos hv₀]
    calc
      _ ≤ ∫ z in A, heatKernel v (x - z) := by
        rw [← integral_indicator hA]
        apply integral_mono_of_nonneg
          (ae_of_all _ fun z => mul_nonneg (heatKernel_nonneg _ _) (hf₀ z))
          ((integrable_heatKernel_sub hv₀ x).indicator hA)
        exact ae_of_all _ fun z => by
          by_cases hz : z ∈ A
          · rw [indicator_of_mem hz]
            exact mul_le_of_le_one_right (heatKernel_nonneg _ _) (hf₁ z)
          · change heatKernel v (x - z) * f z ≤ A.indicator _ z
            rw [indicator_of_notMem hz, show f z = 0 from by
              by_contra hn
              exact hz (hs z hn), mul_zero]
      _ ≤ Real.sqrt 2 * Real.exp (-(r ^ 2) / (4 * v)) :=
        integral_heatKernel_tail_le hv₀ hr.le x
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.sqrt_nonneg _)
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  · rw [heatFlow, if_neg hv₀, show f x = 0 from by
      by_contra hn
      exact hr.not_ge (by simpa using hs x hn)]
    positivity

/-- Outside the outer source range or inside half the annular radius,
the distance to the support is at least a quarter of the radius. -/
theorem annular_heat_le {f : ℝ → ℝ}
    (hf₀ : ∀ z, 0 ≤ f z) (hf₁ : ∀ z, f z ≤ 1)
    {r h v x : ℝ} (hr : 0 < r) (hv : v ≤ h)
    (hs : ∀ z, f z ≠ 0 → 3 * r / 4 ≤ |z| ∧ |z| ≤ 3 * r)
    (hx : |x| ≤ r / 2 ∨ 4 * r < |x|) :
    heatFlow f v x ≤ Real.sqrt 2 * Real.exp (-(r ^ 2) / (64 * h)) := by
  have hs' (z : ℝ) (hz : f z ≠ 0) : r / 4 ≤ |x - z| := by
    obtain ⟨hl, hu⟩ := hs z hz
    rcases hx with hx | hx
    · linarith [abs_sub_abs_le_abs_sub z x, abs_sub_comm z x]
    · linarith [abs_sub_abs_le_abs_sub x z]
  convert heatFlow_le_of_separation hf₀ hf₁ (by positivity : 0 < r / 4) hv hs' using 3
  ring

/-- Test for the closed spatial tail, used both by the annular bound
and by the later-response cutoff deficit. -/
noncomputable def tailTest (R : ℝ) : ℝ → ℝ :=
  {z : ℝ | R ≤ |z|}.indicator (fun _ => 1)

theorem measurable_tailTest (R : ℝ) : Measurable (tailTest R) :=
  measurable_const.indicator (measurableSet_le measurable_const continuous_abs.measurable)

/-- The expectation of a heat-transported tail under the initial
law is exponentially small from a single initial exponential square
moment. The same constant works for every lag up to the horizon. -/
theorem heat_transport_tail_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {b m h v R L : ℝ} (hb : 0 < b) (hm : 0 < m) (hmh : m ≤ h)
    (hv : v ≤ h) (hR : 0 < R)
    (hi : Integrable (fun x : ℝ => Real.exp (b * x ^ 2 / m)) ρ)
    (hM : (∫ x, Real.exp (b * x ^ 2 / m) ∂ρ) ≤ L) :
    (∫ x, heatFlow (tailTest R) v x ∂ρ) ≤
      (L + Real.sqrt 2) * Real.exp (-(min (b / 4) (1 / 16) * R ^ 2) / h) := by
  let a := min (b / 4) (1 / 16)
  let e := Real.exp (-(a * R ^ 2) / h)
  have ha : 0 ≤ a := le_min (by positivity) (by norm_num)
  have hh := hm.trans_le hmh
  have hf₀ (x : ℝ) : 0 ≤ tailTest R x := indicator_nonneg (fun _ _ => zero_le_one) x
  have hf₁ (x : ℝ) : tailTest R x ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) x
  have hsmall (x : ℝ) (hx : |x| ≤ R / 2) :
      heatFlow (tailTest R) v x ≤ Real.sqrt 2 * e := by
    have hsep (z : ℝ) (hz : tailTest R z ≠ 0) : R / 2 ≤ |x - z| := by
      have hz' : z ∈ {z : ℝ | R ≤ |z|} := by
        by_contra hn
        exact hz (indicator_of_notMem hn _)
      change R ≤ |z| at hz'
      linarith [abs_sub_abs_le_abs_sub z x, abs_sub_comm z x]
    refine (heatFlow_le_of_separation hf₀ hf₁
      (by positivity : 0 < R / 2) hv hsep).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.sqrt_nonneg _)
    dsimp [e]
    have hcoef := mul_le_mul_of_nonneg_right (min_le_right (b / 4) (1 / 16)) (sq_nonneg R)
    have he : -(R / 2) ^ 2 / (4 * h) = -(1 / 16 * R ^ 2) / h := by ring
    rw [he]
    exact div_le_div_of_nonneg_right (neg_le_neg hcoef) hh.le
  have hlarge (x : ℝ) (hx : R / 2 < |x|) :
      1 ≤ e * Real.exp (b * x ^ 2 / m) := by
    dsimp [e]
    rw [← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hs := pow_le_pow_left₀ (show 0 ≤ R / 2 by positivity) hx.le 2
    rw [sq_abs] at hs
    have hb' : a * R ^ 2 ≤ b * x ^ 2 := by
      have hl := mul_le_mul_of_nonneg_right (min_le_left (b / 4) (1 / 16)) (sq_nonneg R)
      have hu := mul_le_mul_of_nonneg_left hs hb.le
      linarith only [hl, hu]
    have hc : a * R ^ 2 / h ≤ b * x ^ 2 / m :=
      (div_le_div_of_nonneg_right hb' hh.le).trans
        (div_le_div_of_nonneg_left (by positivity) hm hmh)
    rw [neg_div]
    linarith only [hc]
  have hbound (x : ℝ) : heatFlow (tailTest R) v x ≤
      e * Real.exp (b * x ^ 2 / m) + Real.sqrt 2 * e := by
    by_cases hx : |x| ≤ R / 2
    · exact (hsmall x hx).trans (le_add_of_nonneg_left (by dsimp [e]; positivity))
    · have hP : heatFlow (tailTest R) v x ≤ 1 := by
        by_cases hv₀ : 0 < v
        · exact heatFlow_le_of_nonneg_of_le (measurable_tailTest R) hf₀ hf₁ hv₀ x
        · rw [heatFlow, if_neg hv₀]
          exact hf₁ x
      exact hP.trans ((hlarge x (lt_of_not_ge hx)).trans
        (le_add_of_nonneg_right (by dsimp [e]; positivity)))
  calc
    _ ≤ ∫ x, e * Real.exp (b * x ^ 2 / m) + Real.sqrt 2 * e ∂ρ :=
      integral_mono_of_nonneg (ae_of_all _ (heatFlow_nonneg_of_nonneg hf₀ v))
        ((hi.const_mul e).add (integrable_const _)) (ae_of_all _ hbound)
    _ = e * (∫ x, Real.exp (b * x ^ 2 / m) ∂ρ) + Real.sqrt 2 * e := by
      rw [integral_add (hi.const_mul e) (integrable_const _), integral_const_mul, integral_const]
      simp
    _ ≤ _ := by
      change _ ≤ (L + Real.sqrt 2) * e
      rw [add_mul, mul_comm e]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le) _

end SBM.SelectionAnnularHeat
