import SBM.FrozenGrowthGrid
import SBM.Duhamel
import SBM.SelectionInitialLocalization
import SBM.NormalizedGapMeasure
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set
open scoped ENNReal

namespace SBM

/-- The incoming exponential gap bound supplies the normalized
initial fourth moment used by the tilted grid. -/
theorem normalizedGap_fourth_le_of_gaussian
    {μ : Measure ℝ} (center : ℝ) {m b L : ℝ} (hm : 0 < m) (hb : 0 < b)
    (hG : Integrable (fun x => Real.exp (b * (x - center) ^ 2 / m)) μ)
    (hL : (∫ x, Real.exp (b * (x - center) ^ 2 / m) ∂μ) ≤ L) :
    Integrable (fun x => (x - center) ^ 4) μ ∧
      (∫ x, (x - center) ^ 4 ∂μ) ≤ (2 * L / b ^ 2) * m ^ 2 := by
  let D := 2 * m ^ 2 / b ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hw (x : ℝ) : (x - center) ^ 4 ≤ D * Real.exp (b * (x - center) ^ 2 / m) := by
    let z := b * (x - center) ^ 2 / m
    have hz : 0 ≤ z := by dsimp only [z]; positivity
    have he := Real.pow_div_factorial_le_exp z hz 2
    have h := mul_le_mul_of_nonneg_left he hD
    refine h.trans' ?_
    change (x - center) ^ 4 ≤ D * (z ^ 2 / (Nat.factorial 2 : ℝ))
    norm_num [Nat.factorial]
    dsimp only [D, z]
    field_simp [hm.ne', hb.ne']
    ring_nf
    exact le_rfl
  have hI : Integrable (fun x => (x - center) ^ 4) μ :=
    (hG.const_mul D).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hw x)
  refine ⟨hI, (integral_mono hI (hG.const_mul D) hw).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hL hD).trans_eq (by dsimp only [D]; ring)

/-- The archived weaker Gaussian screen at the freeze time dominates
each corresponding backward-heated screen on the growth grid. -/
theorem frozenGrowth_initial_heat_screen_le
    (a center : ℝ) (N j : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb' : b * (1 + 2 * (3 / 16)) ≤ 3 / 16)
    {v : ℝ → ℝ} (hv : Integrable v) (hv₀ : ∀ x, 0 ≤ v x) :
    let h := frozenGrowthScale N j
    let t := frozenGrowthTime a N j - a
    (∫ x, heatFlow (fun y => Real.exp (-(3 / 16 : ℝ) * ((y - center) / Real.sqrt h) ^ 2)) t x *
       v x) / h ≤ (∫ x, Real.exp (-b * (x - center) ^ 2 / h) * v x) / h := by
  intro h t
  have hh : 0 < h := frozenGrowthScale_pos N j
  have ht : t ≤ h := by
    dsimp only [t, h, frozenGrowthTime]
    linarith [frozenGrowthScale_pos N N]
  let φ (x : ℝ) := Real.exp (-(3 / 16 : ℝ) * ((x - center) / Real.sqrt h) ^ 2)
  let ψ (x : ℝ) := Real.exp (-b * (x - center) ^ 2 / h)
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  have hψ : Measurable ψ := by dsimp [ψ]; fun_prop
  have hφB (x : ℝ) : |φ x| ≤ 1 := by
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  have hψB (x : ℝ) : |ψ x| ≤ 1 := by
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg _)) hh.le)
  have he : φ = fun x => Real.exp (-(3 / 16 : ℝ) * (x - center) ^ 2 / h) := by
    funext x
    dsimp only [φ]
    rw [div_pow, Real.sq_sqrt hh.le, mul_div_assoc]
  have hFlow : Measurable (heatFlow φ t) :=
    (measurable_heatFlow_pair hφ).comp (measurable_const.prodMk measurable_id)
  apply div_le_div_of_nonneg_right _ hh.le
  apply integral_mono
  · exact hv.bdd_mul hFlow.aestronglyMeasurable
      ⟨1, fun x => by rw [Real.norm_eq_abs]; exact abs_heatFlow_le hφ hφB t x⟩
  · exact hv.bdd_mul hψ.aestronglyMeasurable
      ⟨1, fun x => by rw [Real.norm_eq_abs]; exact hψB x⟩
  · intro x
    apply mul_le_mul_of_nonneg_right _ (hv₀ x)
    change heatFlow φ t x ≤ ψ x
    rw [he]
    exact SelectionInitialLocalization.heatFlow_gaussian_screen_le (by norm_num) hb hb' hh ht

end SBM
