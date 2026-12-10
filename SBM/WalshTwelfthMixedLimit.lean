import SBM.WhiteNoiseTwelfthFiniteSlabs
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Squared mixed $L^2(\mathrm{time\text{-}space}; L^{12}(P))$ norm.
The extended value allows the definition before any integrability claim. -/
noncomputable def walshMixedEnergy12 (P : Measure Ω) (g : Ω × SpaceTime → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, eLpNorm (fun ω ↦ g (ω, z)) 12 P ^ 2 ∂intensity

theorem measurable_walshMixedSection12 [SFinite P] {g : Ω × SpaceTime → ℝ}
    (hg : Measurable g) : Measurable (fun z ↦ eLpNorm (fun ω ↦ g (ω, z)) 12 P) := by
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (12 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
  exact (hg.enorm.pow_const (12 : ℝ≥0∞).toReal).lintegral_prod_left'.pow_const _

private theorem eLpNorm_two_pow {X : Ω → ℝ} :
    eLpNorm X 2 P ^ 2 = ∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℕ) ∂P := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top]
  norm_num only [ENNReal.toReal_ofNat]
  simpa only [ENNReal.rpow_ofNat] using
    (lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := P) (f := X)
      (q := 2) (by norm_num)).symm

/-- The mixed norm controls the product $L^2$ norm on a probability space. -/
theorem eLpNorm_two_sq_le_walshMixedEnergy12 [IsProbabilityMeasure P]
    {g : Ω × SpaceTime → ℝ} (hg : Measurable g) :
    eLpNorm g 2 (noiseProductMeasure P) ^ 2 ≤ walshMixedEnergy12 P g := by
  rw [eLpNorm_two_pow, noiseProductMeasure, lintegral_prod_symm' _ (hg.enorm.pow_const _)]
  apply lintegral_mono
  intro z
  change (∫⁻ ω, ‖g (ω, z)‖ₑ ^ (2 : ℕ) ∂P) ≤ eLpNorm (fun ω ↦ g (ω, z)) 12 P ^ 2
  rw [← eLpNorm_two_pow]
  exact pow_le_pow_left' (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    (hg.comp (measurable_id.prodMk measurable_const) : Measurable (fun ω ↦ g (ω, z))).aestronglyMeasurable) 2

/-- Minkowski in both factors, expressed with an extended square root. -/
theorem walshMixedEnergy12_add_rpow_le [SFinite P] {g h : Ω × SpaceTime → ℝ}
    (hg : Measurable g) (hh : Measurable h) :
    walshMixedEnergy12 P (g + h) ^ (2 : ℝ)⁻¹ ≤
      walshMixedEnergy12 P g ^ (2 : ℝ)⁻¹ + walshMixedEnergy12 P h ^ (2 : ℝ)⁻¹ := by
  have hs (z : SpaceTime) : eLpNorm (fun ω ↦ (g + h) (ω, z)) 12 P ≤
      eLpNorm (fun ω ↦ g (ω, z)) 12 P + eLpNorm (fun ω ↦ h (ω, z)) 12 P := by
    have hz : Measurable (fun ω : Ω ↦ (ω, z)) := measurable_id.prodMk measurable_const
    exact eLpNorm_add_le (hg.comp hz).aestronglyMeasurable (hh.comp hz).aestronglyMeasurable
      (by norm_num)
  unfold walshMixedEnergy12
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun z ↦ pow_le_pow_left' (hs z) 2)
    (by norm_num)).trans ?_
  have h := ENNReal.lintegral_Lp_add_le (μ := intensity) (p := 2)
    (measurable_walshMixedSection12 (P := P) hg).aemeasurable (measurable_walshMixedSection12 (P := P) hh).aemeasurable
    (by norm_num)
  simpa only [ENNReal.rpow_ofNat, one_div] using h

/-- An eventual converging squared norm budget passes to a limit in
probability. This uses a subsequence and Fatou and requires no uniform
integrability of the twelfth powers. -/
theorem eLpNorm_sq_le_of_tendstoInMeasure_budget {p : ℝ≥0∞}
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {B : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hm : ∀ n, AEStronglyMeasurable (X n) P)
    (hXY : TendstoInMeasure P X atTop Y) (hB : Tendsto B atTop (𝓝 b))
    (hbound : ∀ᶠ n in atTop, eLpNorm (X n) p P ^ 2 ≤ B n) :
    eLpNorm Y p P ^ 2 ≤ b := by
  obtain ⟨k, hk, hlim⟩ := hXY.exists_seq_tendsto_ae
  have hB' : Tendsto (fun n ↦ B (k n) ^ (2 : ℝ)⁻¹) atTop (𝓝 (b ^ (2 : ℝ)⁻¹)) :=
    (ENNReal.continuous_rpow_const.tendsto b).comp (hB.comp hk.tendsto_atTop)
  have hh : ∀ᶠ n in atTop, eLpNorm (X (k n)) p P ≤ B (k n) ^ (2 : ℝ)⁻¹ := by
    filter_upwards [hk.tendsto_atTop.eventually hbound] with n hn
    exact (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).2
      (by simpa only [ENNReal.rpow_ofNat] using hn)
  have hFatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p) (fun n ↦ hm (k n)) Y hlim
  have hle := hFatou.trans ((liminf_le_liminf hh).trans_eq hB'.liminf_eq)
  simpa only [ENNReal.rpow_ofNat] using
    (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).1 hle

variable [IsProbabilityMeasure P] {F : StochasticBasis Ω P} {W : WhiteNoise F}

omit [IsProbabilityMeasure P] in
private theorem walshIntegral_sub_eLpNorm (I : WalshIntegral W) (g h : PredictableL2 F) :
    eLpNorm ((I.integral g : Ω → ℝ) - (I.integral h : Ω → ℝ)) 2 P =
      eLpNorm (g.val - h.val) 2 (noiseProductMeasure P) := by
  let d : PredictableL2 F := ⟨g.val - h.val, g.predictable.sub h.predictable,
    g.squareIntegrable.sub h.squareIntegrable⟩
  have he : I.integral d = I.integral g - I.integral h := by
    simpa [sub_eq_add_neg] using
      I.linear 1 (-1) g h d (ae_of_all _ fun x ↦ by simp [d, sub_eq_add_neg])
  have hIso := congrArg ENNReal.ofReal (I.isometry d)
  rw [ofReal_norm, ofReal_norm, Lp.enorm_def, Lp.enorm_def,
    eLpNorm_congr_ae d.squareIntegrable.coeFn_toLp] at hIso
  rw [← eLpNorm_congr_ae (Lp.coeFn_sub (I.integral g) (I.integral h)), ← he]
  exact hIso

/-- Transfer any finite-approximation twelfth-moment bound to the Walsh
integral under convergence in the exact mixed norm. The square-root
triangle inequality controls the budgets, and the isometry supplies the
$L^2$ convergence used in Fatou. -/
theorem WalshIntegral.memLp_twelve_of_mixed_approximation
    (I : WalshIntegral W) (g : PredictableL2 F) (u : ℕ → PredictableL2 F)
    (hfin : walshMixedEnergy12 P g.val ≠ ∞)
    (hconv : Tendsto (fun n ↦ walshMixedEnergy12 P ((u n).val - g.val)) atTop (𝓝 0))
    (happrox : ∀ n, eLpNorm (I.integral (u n) : Ω → ℝ) 12 P ^ 2 ≤
      11 * walshMixedEnergy12 P (u n).val) :
    MemLp (I.integral g : Ω → ℝ) 12 P ∧
      eLpNorm (I.integral g : Ω → ℝ) 12 P ^ 2 ≤ 11 * walshMixedEnergy12 P g.val := by
  let E := walshMixedEnergy12 P g.val
  let D (n : ℕ) := walshMixedEnergy12 P ((u n).val - g.val)
  let B (n : ℕ) := 11 * (D n ^ (2 : ℝ)⁻¹ + E ^ (2 : ℝ)⁻¹) ^ (2 : ℕ)
  have hg := g.predictable.mono F.predictable_le le_rfl
  have hu (n : ℕ) := (u n).predictable.mono F.predictable_le le_rfl
  have hroot : Tendsto (fun n ↦ D n ^ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ D n ^ (2 : ℝ)⁻¹) atTop (𝓝 ((0 : ℝ≥0∞) ^ (2 : ℝ)⁻¹)) :=
      (ENNReal.continuous_rpow_const.tendsto 0).comp hconv
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)] using ht
  have hB : Tendsto B atTop (𝓝 (11 * E)) := by
    have hs := hroot.add (tendsto_const_nhds (x := E ^ (2 : ℝ)⁻¹))
    have ht := ENNReal.Tendsto.const_mul (a := 11) (ENNReal.Tendsto.pow (n := 2) hs) (Or.inr (by norm_num))
    have hpow : (E ^ (2 : ℝ)⁻¹) ^ (2 : ℕ) = E := by
      rw [← ENNReal.rpow_mul_natCast]
      norm_num
    simpa only [B, zero_add, hpow] using ht
  have hbd (n : ℕ) : walshMixedEnergy12 P (u n).val ≤ (D n ^ (2 : ℝ)⁻¹ + E ^ (2 : ℝ)⁻¹) ^ 2 := by
    have h := walshMixedEnergy12_add_rpow_le (P := P) ((hu n).sub hg) hg
    change walshMixedEnergy12 P ((u n).val - g.val + g.val) ^ (2 : ℝ)⁻¹ ≤ _ at h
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
      (by simpa only [ENNReal.rpow_ofNat] using eLpNorm_two_sq_le_walshMixedEnergy12 ((hu n).sub hg))
  have hμ := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (fun n ↦ Lp.aestronglyMeasurable (I.integral (u n))) (Lp.aestronglyMeasurable (I.integral g)) hL2
  have hb := eLpNorm_sq_le_of_tendstoInMeasure_budget (fun n ↦ Lp.aestronglyMeasurable (I.integral (u n)))
    hμ hB (Eventually.of_forall fun n ↦ (happrox n).trans (mul_le_mul_left' (hbd n) 11))
  refine ⟨⟨Lp.aestronglyMeasurable _, lt_top_iff_ne_top.mpr fun he ↦ ?_⟩, hb⟩
  rw [he, ENNReal.top_pow (by norm_num)] at hb
  exact ENNReal.mul_ne_top (by norm_num) hfin (top_le_iff.mp hb)

end SBM
