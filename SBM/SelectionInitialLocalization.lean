import SBM.SelectionScreenedVariance
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory Set
open scoped ENNReal

namespace SBM.SelectionInitialLocalization

open SBM

/-- Spatial exponential weight at the proposal scale. -/
noncomputable def gapWeight (b m x z : ℝ) : ℝ := Real.exp (b * (z - x) ^ 2 / m)

noncomputable def localizationConstant (b : ℝ) : ℝ := Real.sqrt 2 * Real.exp (8 * b)

/-- Gaussian domination for the unbounded terminal weight on the
physical source support. The doubled heat kernel has mass one. -/
theorem heatKernel_mul_gapWeight_le {b m t x z : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8)
    (hm : 0 < m) (ht : 0 < t) (htm : t ≤ m)
    (hz : |z - x| ≤ 2 * Real.sqrt m) (y : ℝ) :
    heatKernel t (z - y) * gapWeight b m x y ≤ localizationConstant b * heatKernel (2 * t) (z - y) := by
  have hloc : (z - x) ^ 2 ≤ 4 * m := by
    have h := pow_le_pow_left₀ (abs_nonneg (z - x)) hz 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hm.le] at h
    nlinarith only [h]
  have hgeom : (y - x) ^ 2 ≤ 2 * (z - y) ^ 2 + 2 * (z - x) ^ 2 := by
    nlinarith [sq_nonneg (y + x - 2 * z)]
  have hco : 2 * b / m ≤ (4 * t)⁻¹ := by
    calc
      _ ≤ (1 / 4 : ℝ) / m := div_le_div_of_nonneg_right (by linarith) hm.le
      _ ≤ (1 / 4 : ℝ) / t := div_le_div_of_nonneg_left (by positivity) ht htm
      _ = _ := by ring
  have hexp : -((z - y) ^ 2) / (2 * t) + b * (y - x) ^ 2 / m ≤
      8 * b + -((z - y) ^ 2) / (2 * (2 * t)) := by
    have h₁ := mul_le_mul_of_nonneg_left hgeom (div_nonneg hb₀ hm.le)
    have h₂ := mul_le_mul_of_nonneg_left hloc (show 0 ≤ 2 * b / m by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hco (sq_nonneg (z - y))
    have ht₂ : (2 * t)⁻¹ = 2 * (4 * t)⁻¹ := by ring
    have ht₄ : (2 * (2 * t))⁻¹ = (4 * t)⁻¹ := by ring
    have hm₁ : m * m⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
    simp only [div_eq_mul_inv, ht₂, ht₄] at h₁ h₂ h₃ ⊢
    nlinarith only [h₁, h₂, h₃, congrArg (fun q => b * q) hm₁]
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hd : Real.sqrt (2 * Real.pi * (2 * t)) = Real.sqrt 2 * Real.sqrt (2 * Real.pi * t) := by
    rw [show 2 * Real.pi * (2 * t) = 2 * (2 * Real.pi * t) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  unfold gapWeight localizationConstant heatKernel
  rw [if_pos ht, if_pos (by positivity : 0 < 2 * t), hd]
  calc
    _ = (Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-((z - y) ^ 2) / (2 * t) + b * (y - x) ^ 2 / m) := by rw [Real.exp_add]; ring
    _ ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (8 * b + -((z - y) ^ 2) / (2 * (2 * t))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = _ := by rw [Real.exp_add, mul_inv_rev]; field_simp [hs.ne']

/-- The bounded terminal tests used before removing the truncation
have a uniform backward heat bound on the source support. -/
theorem heatFlow_gapWeight_cut_le {b m t x z R : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8)
    (hm : 0 < m) (htm : t ≤ m) (hR : 0 ≤ R)
    (hz : |z - x| ≤ 2 * Real.sqrt m) :
    heatFlow (fun y => min R (gapWeight b m x y)) t z ≤ localizationConstant b := by
  by_cases ht : 0 < t
  · rw [heatFlow, if_pos ht]
    have hker := (integrable_heatKernel_sub (by positivity : 0 < 2 * t) z).const_mul (localizationConstant b)
    refine (integral_mono_of_nonneg (ae_of_all _ fun y =>
      mul_nonneg (heatKernel_nonneg _ _) (le_min hR (Real.exp_pos _).le)) hker ?_).trans_eq ?_
    · exact ae_of_all _ fun y =>
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (heatKernel_nonneg _ _)).trans
          (heatKernel_mul_gapWeight_le hb₀ hb hm ht htm hz y)
    · rw [integral_const_mul, integral_heatKernel_sub (by positivity : 0 < 2 * t), mul_one]
  · rw [heatFlow, if_neg ht]
    refine (min_le_right _ _).trans ?_
    have hloc := pow_le_pow_left₀ (abs_nonneg (z - x)) hz 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hm.le] at hloc
    have he : b * (z - x) ^ 2 / m ≤ 8 * b := by
      apply (div_le_iff₀ hm).2
      have h₁ := mul_le_mul_of_nonneg_left hloc hb₀
      have h₂ := mul_nonneg hb₀ hm.le
      nlinarith only [h₁, h₂]
    exact (Real.exp_le_exp.mpr he).trans (le_mul_of_one_le_left (Real.exp_pos _).le
      (by simp : 1 ≤ Real.sqrt 2))

/-- Removing nonnegative truncations when all truncated integrals have
a common finite bound. This also proves integrability of the limiting
weight times the gap. -/
theorem integrable_mul_of_truncation_bounds {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {Z W : E → ℝ} (hZ : Integrable Z μ) (hW : Measurable W)
    (hZ₀ : ∀ p, 0 ≤ Z p) (hW₀ : ∀ p, 0 ≤ W p) {K : ℝ}
    (h : ∀ n : ℕ, (∫ p, Z p * min (n : ℝ) (W p) ∂μ) ≤ K) :
    Integrable (fun p => Z p * W p) μ ∧ (∫ p, Z p * W p ∂μ) ≤ K := by
  let f := fun n : ℕ => fun p => Z p * min (n : ℝ) (W p)
  have hf₀ (n : ℕ) (p : E) : 0 ≤ f n p :=
    mul_nonneg (hZ₀ p) (le_min (Nat.cast_nonneg n) (hW₀ p))
  have hfi (n : ℕ) : Integrable (f n) μ :=
    (hZ.mul_const (n : ℝ)).mono'
      (hZ.aestronglyMeasurable.mul (measurable_const.min hW).aestronglyMeasurable)
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (hf₀ n p)]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hZ₀ p))
  have heq : (fun p => ENNReal.ofReal (Z p * W p)) =
      fun p => ⨆ n : ℕ, ENNReal.ofReal (f n p) := by
    ext p
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (hZ₀ p)))
    obtain ⟨n, hn⟩ := exists_nat_ge (W p)
    exact (le_iSup (fun j => ENNReal.ofReal (f j p)) n).trans' (by simp [f, min_eq_right hn])
  have hm : Monotone (fun n : ℕ => fun p => ENNReal.ofReal (f n p)) :=
    fun n k hnk p => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (min_le_min_right _ (Nat.cast_le.mpr hnk)) (hZ₀ p))
  have hbound : (∫⁻ p, ENNReal.ofReal (Z p * W p) ∂μ) ≤ ENNReal.ofReal K := by
    rw [heq, lintegral_iSup' (fun n => (hfi n).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun p n k hnk => hm hnk p)]
    exact iSup_le fun n => (le_of_eq (ofReal_integral_eq_lintegral_ofReal (hfi n)
      (ae_of_all _ (hf₀ n))).symm).trans (ENNReal.ofReal_le_ofReal (h n))
  have hnonneg : ∀ᵐ p ∂μ, 0 ≤ Z p * W p := ae_of_all _ fun p => mul_nonneg (hZ₀ p) (hW₀ p)
  have hFin : Integrable (fun p => Z p * W p) μ :=
    ⟨hZ.aestronglyMeasurable.mul hW.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnonneg).2 (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hK : 0 ≤ K := (integral_nonneg (hf₀ 0)).trans (h 0)
  refine ⟨hFin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hFin.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal hK)

/-- The exact backward expectation identity for bounded terminal tests
implies localization of the terminal gap, including its exponential
integrability. The measure may be the law restricted to a selected start. -/
theorem weighted_gap_bound_of_backward {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s m x b : ℝ} (hm : 0 < m) (hb₀ : 0 ≤ b) (hb : b ≤ 1 / 8)
    {Z : Ω × ℝ → ℝ} (hZ : Integrable Z (μ.prod volume)) (hZ₀ : ∀ p, 0 ≤ Z p)
    {S : Ω × (ℝ × ℝ) → ℝ}
    (hSi : Integrable S (μ.prod ((volume.restrict (Ioc s (s + m))).prod (volume : Measure ℝ))))
    (hS₀ : ∀ p, 0 ≤ S p)
    (hSsupport : ∀ ω v z, |z - x| > 2 * Real.sqrt m → S (ω, v, z) = 0)
    (hback : ∀ n : ℕ, (∫ p, Z p * min (n : ℝ) (gapWeight b m x p.2) ∂μ.prod volume) =
      ∫ p, S p * heatFlow (fun y => min (n : ℝ) (gapWeight b m x y)) (s + m - p.2.1) p.2.2
        ∂μ.prod ((volume.restrict (Ioc s (s + m))).prod (volume : Measure ℝ))) :
    Integrable (fun p => Z p * gapWeight b m x p.2) (μ.prod volume) ∧
      (∫ p, Z p * gapWeight b m x p.2 ∂μ.prod volume) ≤
        localizationConstant b *
          ∫ p, S p ∂μ.prod ((volume.restrict (Ioc s (s + m))).prod (volume : Measure ℝ)) := by
  have hW : Measurable (fun p : Ω × ℝ => gapWeight b m x p.2) := by unfold gapWeight; fun_prop
  refine integrable_mul_of_truncation_bounds hZ hW hZ₀ (fun _ => (Real.exp_pos _).le) (fun n => ?_)
  rw [hback]
  have hT (v z : ℝ) : 0 ≤ heatFlow (fun y => min (n : ℝ) (gapWeight b m x y)) (s + m - v) z :=
    SelectionScreenedVariance.heatFlow_nonneg_of_nonneg
      (fun _ => le_min (Nat.cast_nonneg n) (Real.exp_pos _).le) _ _
  have hAE : ∀ᵐ p ∂μ.prod ((volume.restrict (Ioc s (s + m))).prod (volume : Measure ℝ)),
      p.2.1 ∈ Ioc s (s + m) := by
    have hp : Measurable (fun p : Ω × (ℝ × ℝ) => p.2.1) := measurable_fst.comp measurable_snd
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage hp)]
    refine ae_of_all _ fun _ => ?_
    have hp' : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage hp')]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hv => ae_of_all _ fun _ => hv
  refine (integral_mono_of_nonneg (ae_of_all _ fun p => mul_nonneg (hS₀ p) (hT _ _))
      (hSi.const_mul (localizationConstant b)) ?_).trans_eq (integral_const_mul _ _)
  filter_upwards [hAE] with p hp
  by_cases hloc : |p.2.2 - x| ≤ 2 * Real.sqrt m
  · rw [mul_comm (localizationConstant b)]
    exact mul_le_mul_of_nonneg_left (heatFlow_gapWeight_cut_le hb₀ hb hm
      (by linarith [hp.1]) (Nat.cast_nonneg n) hloc) (hS₀ p)
  · rw [hSsupport _ _ _ (lt_of_not_ge hloc), zero_mul, mul_zero]

/-- The exponential spatial mass dominates the total gap mass almost
surely. This uses the integrability proved by localization, so it also
applies when the Bochner integral needs exceptional paths removed. -/
theorem gap_mass_le_weighted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m b x : ℝ} (hm : 0 < m) (hb : 0 ≤ b)
    {Z : Ω × ℝ → ℝ} (hZ : Integrable Z (μ.prod volume)) (hZ₀ : ∀ p, 0 ≤ Z p)
    (hT : Integrable (fun p => Z p * gapWeight b m x p.2) (μ.prod volume)) :
    ∀ᵐ ω ∂μ, (∫ z, Z (ω, z)) ≤ ∫ z, Z (ω, z) * gapWeight b m x z := by
  filter_upwards [hZ.prod_right_ae, hT.prod_right_ae] with ω hi hj
  refine integral_mono hi hj fun z => ?_
  have hw : 1 ≤ gapWeight b m x z := Real.one_le_exp (by positivity)
  exact le_mul_of_one_le_right (hZ₀ (ω, z)) hw

/-- The backward Gaussian screen is dominated by the weaker initial
screen at every lag up to its scale. -/
theorem heatFlow_gaussian_screen_le {a b h t x y : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hcmp : b * (1 + 2 * a) ≤ a)
    (hh : 0 < h) (hth : t ≤ h) :
    heatFlow (fun z => Real.exp (-a * (z - x) ^ 2 / h)) t y ≤
      Real.exp (-b * (y - x) ^ 2 / h) := by
  by_cases ht : 0 < t
  · let L := h / (2 * a)
    have hL : 0 < L := by dsimp [L]; positivity
    let K := Real.sqrt (2 * Real.pi * L)
    have hK : 0 < K := by dsimp [K]; positivity
    have hφ (z : ℝ) : Real.exp (-a * (z - x) ^ 2 / h) = K * heatKernel L (z - x) := by
      rw [heatKernel, if_pos hL, ← mul_assoc]
      change Real.exp _ = K * K⁻¹ * Real.exp _
      rw [mul_inv_cancel₀ hK.ne', one_mul]
      congr 1
      dsimp [L]
      field_simp [ha.ne', hh.ne']
    have hhFlow : heatFlow (fun z => Real.exp (-a * (z - x) ^ 2 / h)) t y =
        K * heatKernel (t + L) (y - x) := by
      rw [heatFlow, if_pos ht]
      simp_rw [hφ, show ∀ p q : ℝ, p * (K * q) = K * (p * q) by intros; ring]
      rw [integral_const_mul, integral_heatKernel_mul_heatKernel ht hL]
    have hLag : 0 < t + L := add_pos ht hL
    have hR : 0 < Real.sqrt (2 * Real.pi * (t + L)) := Real.sqrt_pos.mpr (by positivity)
    have hn : K * (Real.sqrt (2 * Real.pi * (t + L)))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      apply (div_le_one hR).2
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hd : 2 * (t + L) ≤ h * (1 + 2 * a) / a := by
      calc
        _ ≤ 2 * (h + L) := by linarith
        _ = _ := by dsimp [L]; field_simp [ha.ne']; ring
    have hratio : b / h ≤ (2 * (t + L))⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ (by positivity : 0 < 2 * (t + L))).2
      calc
        _ ≤ (b / h) * (h * (1 + 2 * a) / a) := mul_le_mul_of_nonneg_left hd (div_nonneg hb hh.le)
        _ = b * (1 + 2 * a) / a := by field_simp [hh.ne']
        _ ≤ 1 := (div_le_one ha).2 hcmp
    have hExp : -(y - x) ^ 2 / (2 * (t + L)) ≤ -b * (y - x) ^ 2 / h := by
      have hx := mul_le_mul_of_nonneg_right hratio (sq_nonneg (y - x))
      simp only [div_eq_mul_inv] at hx ⊢
      nlinarith only [hx]
    rw [hhFlow, heatKernel, if_pos hLag, ← mul_assoc]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hn).trans (Real.exp_le_exp.mpr hExp)
  · rw [heatFlow, if_neg ht]
    have hb' : b ≤ a := by nlinarith [mul_nonneg hb ha.le]
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg hb') (sq_nonneg _)) hh.le

end SBM.SelectionInitialLocalization
