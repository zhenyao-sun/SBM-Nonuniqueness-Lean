import SBM.FinitePointSourceHeatGaussianUpper
import SBM.FinitePointSourceHeatFreeDomination

open MeasureTheory Set
open scoped NNReal

namespace SBM

private theorem heatKernel_at_zero_scale {s : ℝ} (hs : 0 < s) :
    heatKernel s 0 = heatKernel 1 0 / Real.sqrt s := by
  have hr := Real.sqrt_pos.mpr hs
  have h := heatKernel_sq_scale hr zero_lt_one 0
  rw [Real.sq_sqrt hs.le, one_mul, mul_zero] at h
  exact (eq_div_iff hr.ne').mpr (by rw [mul_comm]; exact h.symm)

private theorem heatKernel_gaussian_factor {s : ℝ} (hs : 0 < s) (z : ℝ) :
    heatKernel s z = heatKernel s 0 * Real.exp (-(z ^ 2 / (2 * s))) := by
  simp only [heatKernel, if_pos hs, neg_div, zero_pow (by decide : 2 ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one]

private theorem lastHalf_gaussian_factor {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Real.sqrt (heatKernel s 0 * heatKernel (3 * s / 4) x) =
      (Real.sqrt (heatKernel 1 0 * heatKernel (3 / 4) 0)) / Real.sqrt s *
        Real.exp (-(1 / 3) * x ^ 2 / s) := by
  have hr := Real.sqrt_pos.mpr hs
  have hscale := heatKernel_sq_scale hr (by norm_num : 0 < (3 / 4 : ℝ)) 0
  rw [Real.sq_sqrt hs.le, mul_zero] at hscale
  have hscale' : heatKernel (3 * s / 4) 0 = heatKernel (3 / 4) 0 / Real.sqrt s := by
    apply (eq_div_iff hr.ne').mpr
    rw [show 3 * s / 4 = (3 / 4) * s by ring, mul_comm]
    exact hscale.symm
  have hExp (t : ℝ) : Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
    have h : Real.exp t = Real.exp (t / 2) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [h, Real.sqrt_sq (Real.exp_pos _).le]
  rw [heatKernel_gaussian_factor (show 0 < 3 * s / 4 by positivity), heatKernel_at_zero_scale hs, hscale',
    ← mul_assoc, div_mul_div_comm, Real.sqrt_mul (div_nonneg (mul_nonneg (heatKernel_nonneg _ _)
      (heatKernel_nonneg _ _)) (mul_nonneg hr.le hr.le)), Real.sqrt_div (mul_nonneg (heatKernel_nonneg _ _)
      (heatKernel_nonneg _ _)), Real.sqrt_mul_self hr.le, hExp]
  congr 2
  field_simp
  ring

private theorem spectral_split_hypotheses {q b y : ℝ} (hq : 0 < q) (hb : 0 ≤ b)
    :
    let a := 2 * (b + (q ^ 2)⁻¹ + y ^ 2)
    b < a ∧ (q ^ 2)⁻¹ ≤ a ∧ |y / Real.sqrt a| ≤ 1 ∧
      1 / 2 ≤ (a - b) / a ∧ (a - b) / a ≤ 1 := by
  intro a
  have hi : 0 < (q ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hq)
  have hs : 0 ≤ y ^ 2 := sq_nonneg y
  have ha : 0 < a := by dsimp [a]; linarith
  have hr := Real.sqrt_pos.mpr ha
  have hy : |y| ≤ Real.sqrt a := by
    have hy' : |y| ^ 2 ≤ (Real.sqrt a) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt ha.le]
      dsimp [a]
      linarith
    nlinarith [abs_nonneg y, hr.le]
  refine ⟨by dsimp [a]; linarith, by dsimp [a]; linarith, ?_, ?_, ?_⟩
  · simpa only [abs_div, abs_of_pos hr, div_le_iff₀ hr, one_mul] using hy
  · rw [le_div_iff₀ ha]
    dsimp [a]
    linarith
  · exact (div_le_iff₀ ha).mpr (by linarith)

/-- Both archived global upper bounds, with the exact powers and a
Gaussian spatial factor for the centered kernel. The input comparisons
are supplied by the ordered bridge moments once those are realized. -/
theorem finitePointSourceKilledHeatKernel_global_upper_of_comparison
    {F : ℝ → ℝ} (hF : Measurable F) {B ell K : ℝ}
    (hFB : ∀ z, F z ∈ Icc 0 B) (hell : ell ∈ Ioo (1 / 2 : ℝ) 1)
    (hNorm : ∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF hFB t‖ = Real.exp (-ell * (t : ℝ)))
    (hK : 0 ≤ K) :
    ∃ C > (0 : ℝ), ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
      (∀ {a s : ℝ}, 0 ≤ a → a < s → ∀ y z,
        finitePointSourceKilledHeatKernel v a s y z ∈ Icc 0 (heatKernel (s - a) (z - y))) →
      (∀ {a s : ℝ}, (q ^ 2)⁻¹ ≤ a → a < s → ∀ y z,
        finitePointSourceKilledHeatKernel v a s y z ≤ K * pointSourcePhysicalStationaryKernel F B a s y z) →
      (∀ {b s : ℝ}, 0 < s → 0 ≤ b → b ≤ s / 2 → ∀ y z,
        finitePointSourceKilledHeatKernel v b s y z ≤ C / Real.sqrt s *
          min 1 (((b + (q ^ 2)⁻¹ + y ^ 2) / s) ^ ell)) ∧
      (∀ {s : ℝ}, 0 < s → ∀ z, finitePointSourceKilledHeatKernel v 0 s 0 z ≤
        C / Real.sqrt s * min 1 ((q ^ 2 * s) ^ (-ell)) *
          Real.exp (-(1 / 3) * z ^ 2 / s)) := by
  obtain ⟨G, hG, hg⟩ := exists_relativeGaussian_uniform_L2
  let P := heatKernel 1 0
  let H := Real.sqrt (P * heatKernel (3 / 4) 0)
  let D := 2 * P + H * (K * Real.sqrt G)
  let C := D * (4 : ℝ) ^ ell
  have hP : 0 < P := heatKernel_pos zero_lt_one _
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hj : 0 ≤ K * Real.sqrt G := mul_nonneg hK (Real.sqrt_nonneg _)
  have hD : 0 < D := add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hH hj)
  have hC : 0 < C := mul_pos hD (Real.rpow_pos_of_pos (by norm_num) _)
  have he : 0 ≤ ell := by linarith [hell.1]
  have h4 : 0 < (4 : ℝ) ^ ell := Real.rpow_pos_of_pos (by norm_num) _
  have h4' : 1 ≤ (4 : ℝ) ^ ell := Real.one_le_rpow (by norm_num) he
  refine ⟨C, hC, fun q hq v hv hFree hComp => ?_⟩
  have hQ := sq_pos_of_pos hq
  have hi : 0 < (q ^ 2)⁻¹ := inv_pos.mpr hQ
  have hCore {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (y z : ℝ)
      (hsmall : 2 * (b + (q ^ 2)⁻¹ + y ^ 2) < s / 2) :
      finitePointSourceKilledHeatKernel v b s y z ≤
        C / Real.sqrt s * (((b + (q ^ 2)⁻¹ + y ^ 2) / s) ^ ell) *
          Real.exp (-(1 / 3) * z ^ 2 / s) := by
    let a := 2 * (b + (q ^ 2)⁻¹ + y ^ 2)
    obtain ⟨hba, haI, hy, hv₀, hv₁⟩ := spectral_split_hypotheses (y := y) hq hb
    have hmid : b < s / 2 := hba.trans hsmall
    have hend : s / 2 < s := by linarith
    have hh := finitePointSourceKilledHeatKernel_gaussian_upper_of_comparison hF hFB hNorm
      hK hq.le hb (a := a) hba hsmall hv y z hy hv₀ hv₁
      (hFree hb hba y) (fun x => (hFree hb hmid y x).1)
      (hComp haI hsmall) (fun x => by
        simpa only [show s - s / 2 = s / 2 by ring] using (hFree (by positivity) hend x z).2)
      (C := G) hg
    rw [lastHalf_gaussian_factor hs] at hh
    have har : a / (s / 2) = 4 * ((b + (q ^ 2)⁻¹ + y ^ 2) / s) := by
      dsimp [a]
      ring
    rw [har, Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ))
      (div_nonneg (by positivity) hs.le)] at hh
    refine hh.trans ?_
    have hL : H * (K * Real.sqrt G) ≤ D := le_add_of_nonneg_left (by positivity)
    have hP' : 0 ≤ ((b + (q ^ 2)⁻¹ + y ^ 2) / s) ^ ell :=
      Real.rpow_nonneg (div_nonneg (by positivity) hs.le) _
    calc
      _ = (H * (K * Real.sqrt G) * (4 : ℝ) ^ ell) / Real.sqrt s *
          ((b + (q ^ 2)⁻¹ + y ^ 2) / s) ^ ell * Real.exp (-(1 / 3) * z ^ 2 / s) := by
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL h4.le)
          (Real.sqrt_nonneg _)) hP') (Real.exp_pos _).le
  constructor
  · intro b s hs hb hbs y z
    let u := (b + (q ^ 2)⁻¹ + y ^ 2) / s
    have hu : 0 < u := div_pos (by positivity) hs
    by_cases hh : 2 * (b + (q ^ 2)⁻¹ + y ^ 2) < s / 2
    · have hu' : u ≤ 1 := (div_le_iff₀ hs).mpr (by linarith)
      have hh' : u ^ ell ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow hu.le hu' he
      rw [min_eq_right hh']
      refine (hCore hb hs y z hh).trans ?_
      apply mul_le_of_le_one_right (mul_nonneg (div_nonneg hC.le (Real.sqrt_nonneg _))
          (Real.rpow_nonneg hu.le _))
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) hs.le)
    · have hb' : b < s := by linarith
      have hu' : 1 / 4 ≤ u := (le_div_iff₀ hs).mpr (by linarith [le_of_not_gt hh])
      have hc : ((4 : ℝ) ^ ell)⁻¹ ≤ min 1 (u ^ ell) := by
        apply le_min (inv_le_one_of_one_le₀ h4')
        rw [← Real.inv_rpow (by norm_num : 0 ≤ (4 : ℝ)) ell]
        exact Real.rpow_le_rpow (by norm_num) (by norm_num at hu' ⊢; exact hu') he
      have hscale : heatKernel (s / 4) 0 = (2 * P) / Real.sqrt s := by
        rw [heatKernel_at_zero_scale (show 0 < s / 4 by positivity), Real.sqrt_div hs.le]
        have h : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
        rw [h]
        ring
      calc
        _ ≤ heatKernel (s - b) (z - y) := (hFree hb hb' y z).2
        _ ≤ heatKernel (s / 4) 0 := (heatKernel_le_at_zero (sub_pos.mpr hb') _).trans
          (heatKernel_zero_antitone (by positivity) (by linarith))
        _ = _ := hscale
        _ ≤ D / Real.sqrt s := div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hH hj)) (Real.sqrt_nonneg _)
        _ = C / Real.sqrt s * ((4 : ℝ) ^ ell)⁻¹ := by dsimp [C]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hc (div_nonneg hC.le (Real.sqrt_nonneg _))
  · intro s hs z
    have hQS : 0 < q ^ 2 * s := mul_pos hQ hs
    by_cases hlarge : 4 < q ^ 2 * s
    · have hsmall : 2 * (0 + (q ^ 2)⁻¹ + (0 : ℝ) ^ 2) < s / 2 := by
        simp only [zero_add, zero_pow (by decide : 2 ≠ 0), add_zero]
        have hh : 4 / q ^ 2 < s := (div_lt_iff₀ hQ).mpr (by rwa [mul_comm s])
        rw [div_eq_mul_inv] at hh
        linarith
      have heq : ((0 + (q ^ 2)⁻¹ + (0 : ℝ) ^ 2) / s) ^ ell = (q ^ 2 * s) ^ (-ell) := by
        rw [Real.rpow_neg hQS.le, ← Real.inv_rpow hQS.le ell, mul_inv_rev,
          zero_pow (by decide : 2 ≠ 0), zero_add, add_zero, div_eq_mul_inv, mul_comm]
      rw [min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr he)), ← heq]
      exact hCore le_rfl hs 0 z hsmall
    · have hh : ((4 : ℝ) ^ ell)⁻¹ ≤ min 1 ((q ^ 2 * s) ^ (-ell)) := by
        apply le_min (inv_le_one_of_one_le₀ h4')
        rw [Real.rpow_neg hQS.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hQS _) (Real.rpow_le_rpow hQS.le (le_of_not_gt hlarge) he)
      have hGaussian : Real.exp (-(z ^ 2 / (2 * s))) ≤ Real.exp (-(1 / 3) * z ^ 2 / s) := by
        apply Real.exp_le_exp.mpr
        rw [← neg_div, ← div_div]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg z]) hs.le
      calc
        _ ≤ heatKernel s z := by simpa only [sub_zero] using (hFree le_rfl hs 0 z).2
        _ ≤ (P / Real.sqrt s) * Real.exp (-(1 / 3) * z ^ 2 / s) := by
          rw [heatKernel_gaussian_factor hs, heatKernel_at_zero_scale hs]
          exact mul_le_mul_of_nonneg_left hGaussian (div_nonneg hP.le (Real.sqrt_nonneg _))
        _ ≤ (D / Real.sqrt s) * Real.exp (-(1 / 3) * z ^ 2 / s) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by
            dsimp [D]
            linarith [mul_nonneg hH hj]) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
        _ = C / Real.sqrt s * ((4 : ℝ) ^ ell)⁻¹ * Real.exp (-(1 / 3) * z ^ 2 / s) := by
          dsimp [C]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
          (div_nonneg hC.le (Real.sqrt_nonneg _))) (Real.exp_pos _).le

/-- The global upper estimates under the stochastic bridge input alone.
The principal exponent and the uniform constants come from the exact
stationary profile and the deterministic comparison of the costs. -/
theorem exists_finitePointSourceKilledHeatKernel_global_upper_of_bridgeMoments
    {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2) (Ω : Type*) [MeasurableSpace Ω] :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ z, F z ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∃ C > (0 : ℝ), ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        (∀ {a s : ℝ}, (q ^ 2)⁻¹ ≤ a → a < s → ∀ y z,
          ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ ∃ γ : Ω → ℝ → ℝ,
            (∀ ω, Measurable (γ ω)) ∧ HeatBridgeOrderedMoments μ γ (-v) a s y z ∧
              HeatBridgeOrderedMoments μ γ
                (fun p => (B - F (p.2 / Real.sqrt p.1)) / p.1) a s y z) →
        (∀ {b s : ℝ}, 0 < s → 0 ≤ b → b ≤ s / 2 → ∀ y z,
          finitePointSourceKilledHeatKernel v b s y z ≤ C / Real.sqrt s *
            min 1 (((b + (q ^ 2)⁻¹ + y ^ 2) / s) ^ ell)) ∧
        (∀ {s : ℝ}, 0 < s → ∀ z, finitePointSourceKilledHeatKernel v 0 s 0 z ≤
          C / Real.sqrt s * min 1 ((q ^ 2 * s) ^ (-ell)) *
            Real.exp (-(1 / 3) * z ^ 2 / s)) := by
  obtain ⟨B, hB, F, hF, hFB, ell, hell, hN, K, hK, hComp⟩ :=
    exists_finitePointSourceKilledHeatKernel_uniform_comparison_of_bridgeMoments hd hd' Ω
  obtain ⟨C, hC, hb⟩ := finitePointSourceKilledHeatKernel_global_upper_of_comparison
    hF.measurable hFB hell hN hK.le
  refine ⟨B, hB, F, hF, hFB, ell, hell, hN, C, hC, fun q hq v hv hBridge => hb q hq hv ?_ ?_⟩
  · exact fun ha has => finitePointSourceKilledHeatKernel_mem_Icc_free hq.le ha has hv
  · intro a s ha has y z
    obtain ⟨μ, hμ, γ, hm, hFinite, hStat⟩ := hBridge ha has y z
    letI := hμ
    exact (hComp q hq hv ha has μ γ hm hFinite hStat).2

end SBM
