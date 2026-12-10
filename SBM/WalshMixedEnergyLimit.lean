import SBM.WalshTwelfthMixedLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Squared mixed $L^2(\mathrm{time\text{-}space}; L^p(P))$ norm.
The extended value allows the definition before any integrability claim. -/
noncomputable def walshMixedEnergy (p : ℝ≥0∞) (P : Measure Ω) (g : Ω × SpaceTime → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, eLpNorm (fun ω ↦ g (ω, z)) p P ^ 2 ∂intensity

theorem measurable_walshMixedSection [SFinite P] {g : Ω × SpaceTime → ℝ}
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpTop : p ≠ ⊤) (hg : Measurable g) : Measurable (fun z ↦ eLpNorm (fun ω ↦ g (ω, z)) p P) := by
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm hp₀ hpTop]
  exact (hg.enorm.pow_const p.toReal).lintegral_prod_left'.pow_const _

open private eLpNorm_two_pow from SBM.WalshTwelfthMixedLimit

/-- The mixed norm controls the product $L^2$ norm on a probability space. -/
theorem eLpNorm_two_sq_le_walshMixedEnergy [IsProbabilityMeasure P]
    {p : ℝ≥0∞} (hp : 2 ≤ p) {g : Ω × SpaceTime → ℝ} (hg : Measurable g) :
    eLpNorm g 2 (noiseProductMeasure P) ^ 2 ≤ walshMixedEnergy p P g := by
  rw [eLpNorm_two_pow, noiseProductMeasure, lintegral_prod_symm' _ (hg.enorm.pow_const _)]
  apply lintegral_mono
  intro z
  change (∫⁻ ω, ‖g (ω, z)‖ₑ ^ (2 : ℕ) ∂P) ≤ eLpNorm (fun ω ↦ g (ω, z)) p P ^ 2
  rw [← eLpNorm_two_pow]
  exact pow_le_pow_left' (eLpNorm_le_eLpNorm_of_exponent_le hp
    (hg.comp (measurable_id.prodMk measurable_const) : Measurable (fun ω ↦ g (ω, z))).aestronglyMeasurable) 2

/-- Minkowski in both factors, expressed with an extended square root. -/
theorem walshMixedEnergy_add_rpow_le [SFinite P] {g h : Ω × SpaceTime → ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤) (hg : Measurable g) (hh : Measurable h) :
    walshMixedEnergy p P (g + h) ^ (2 : ℝ)⁻¹ ≤
      walshMixedEnergy p P g ^ (2 : ℝ)⁻¹ + walshMixedEnergy p P h ^ (2 : ℝ)⁻¹ := by
  have hs (z : SpaceTime) : eLpNorm (fun ω ↦ (g + h) (ω, z)) p P ≤
      eLpNorm (fun ω ↦ g (ω, z)) p P + eLpNorm (fun ω ↦ h (ω, z)) p P := by
    have hz : Measurable (fun ω : Ω ↦ (ω, z)) := measurable_id.prodMk measurable_const
    exact eLpNorm_add_le (hg.comp hz).aestronglyMeasurable (hh.comp hz).aestronglyMeasurable
      hp
  unfold walshMixedEnergy
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun z ↦ pow_le_pow_left' (hs z) 2)
    (by norm_num)).trans ?_
  have h := ENNReal.lintegral_Lp_add_le (μ := intensity) (p := 2)
    (measurable_walshMixedSection (P := P) (ne_of_gt (zero_lt_one.trans_le hp)) hpTop hg).aemeasurable (measurable_walshMixedSection (P := P) (ne_of_gt (zero_lt_one.trans_le hp)) hpTop hh).aemeasurable
    (by norm_num)
  simpa only [ENNReal.rpow_ofNat, one_div] using h

variable [IsProbabilityMeasure P] {F : StochasticBasis Ω P} {W : WhiteNoise F}

open private walshIntegral_sub_eLpNorm from SBM.WalshTwelfthMixedLimit

/-- Transfer any finite-approximation moment bound to the Walsh
integral under convergence in the exact mixed norm. The square-root
triangle inequality controls the budgets, and the isometry supplies the
$L^2$ convergence used in Fatou. -/
theorem WalshIntegral.memLp_of_mixed_approximation
    (I : WalshIntegral W) {p C : ℝ≥0∞} (hp : 2 ≤ p) (hpTop : p ≠ ⊤) (hC : C ≠ ⊤)
    (g : PredictableL2 F) (u : ℕ → PredictableL2 F)
    (hfin : walshMixedEnergy p P g.val ≠ ⊤)
    (hconv : Tendsto (fun n ↦ walshMixedEnergy p P ((u n).val - g.val)) atTop (𝓝 0))
    (happrox : ∀ n, eLpNorm (I.integral (u n) : Ω → ℝ) p P ^ 2 ≤
      C * walshMixedEnergy p P (u n).val) :
    MemLp (I.integral g : Ω → ℝ) p P ∧
      eLpNorm (I.integral g : Ω → ℝ) p P ^ 2 ≤ C * walshMixedEnergy p P g.val := by
  let E := walshMixedEnergy p P g.val
  let D (n : ℕ) := walshMixedEnergy p P ((u n).val - g.val)
  let B (n : ℕ) := C * (D n ^ (2 : ℝ)⁻¹ + E ^ (2 : ℝ)⁻¹) ^ (2 : ℕ)
  have hg := g.predictable.mono F.predictable_le le_rfl
  have hu (n : ℕ) := (u n).predictable.mono F.predictable_le le_rfl
  have hroot : Tendsto (fun n ↦ D n ^ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ D n ^ (2 : ℝ)⁻¹) atTop (𝓝 ((0 : ℝ≥0∞) ^ (2 : ℝ)⁻¹)) :=
      (ENNReal.continuous_rpow_const.tendsto 0).comp hconv
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)] using ht
  have hB : Tendsto B atTop (𝓝 (C * E)) := by
    have hs := hroot.add (tendsto_const_nhds (x := E ^ (2 : ℝ)⁻¹))
    have ht := ENNReal.Tendsto.const_mul (a := C) (ENNReal.Tendsto.pow (n := 2) hs) (Or.inr hC)
    have hpow : (E ^ (2 : ℝ)⁻¹) ^ (2 : ℕ) = E := by
      rw [← ENNReal.rpow_mul_natCast]
      norm_num
    simpa only [B, zero_add, hpow] using ht
  have hbd (n : ℕ) : walshMixedEnergy p P (u n).val ≤ (D n ^ (2 : ℝ)⁻¹ + E ^ (2 : ℝ)⁻¹) ^ 2 := by
    have h := walshMixedEnergy_add_rpow_le (P := P) (by exact one_le_two.trans hp) hpTop ((hu n).sub hg) hg
    change walshMixedEnergy p P ((u n).val - g.val + g.val) ^ (2 : ℝ)⁻¹ ≤ _ at h
    rw [sub_add_cancel] at h
    have hc := pow_le_pow_left' h 2
    rwa [← ENNReal.rpow_mul_natCast, show (2 : ℝ)⁻¹ * (2 : ℕ) = 1 by norm_num,
      ENNReal.rpow_one] at hc
  have hL2 : Tendsto (fun n ↦ eLpNorm
      ((I.integral (u n) : Ω → ℝ) - (I.integral g : Ω → ℝ)) 2 P) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hroot (fun _ ↦ zero_le _) _
    intro n
    change eLpNorm ((I.integral (u n) : Ω → ℝ) - (I.integral g : Ω → ℝ)) 2 P ≤ D n ^ (2 : ℝ)⁻¹
    rw [walshIntegral_sub_eLpNorm]
    exact (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).2
      (by simpa only [ENNReal.rpow_ofNat] using eLpNorm_two_sq_le_walshMixedEnergy hp ((hu n).sub hg))
  have hμ := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (fun n ↦ Lp.aestronglyMeasurable (I.integral (u n))) (Lp.aestronglyMeasurable (I.integral g)) hL2
  have hb := eLpNorm_sq_le_of_tendstoInMeasure_budget (fun n ↦ Lp.aestronglyMeasurable (I.integral (u n)))
    hμ hB (Eventually.of_forall fun n ↦ (happrox n).trans (mul_le_mul_left' (hbd n) C))
  refine ⟨⟨Lp.aestronglyMeasurable _, lt_top_iff_ne_top.mpr fun he ↦ ?_⟩, hb⟩
  rw [he, ENNReal.top_pow (by norm_num)] at hb
  exact ENNReal.mul_ne_top hC hfin (top_le_iff.mp hb)

end SBM
