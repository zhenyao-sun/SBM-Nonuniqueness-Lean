import SBM.OrnsteinUhlenbeckPositiveAction
import SBM.OrnsteinUhlenbeckVolterraComparison
import SBM.PointSourceLogarithmicMassSmoothing

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private theorem integrable_logOU_source {f : ℝ → ℝ} (hf : Measurable f)
    (hfi : Integrable f pointSourceStandardGaussian) (hf₀ : ∀ x, 0 ≤ f x)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) {C t : ℝ}
    (hb : ∀ r ∈ Ioo 0 t, ∀ y, |g (r, y)| ≤ C * ouFreeAction f r y) (x : ℝ) :
    (∀ r ∈ Ioo 0 t, Integrable (fun y => freeOUReferenceKernel (t - r) x y * g (r, y))
      pointSourceStandardGaussian) ∧
    IntegrableOn (fun r => ouFreeAction (fun y => g (r, y)) (t - r) x) (Ioo 0 t) := by
  let J (r : ℝ) := ouFreeAction (fun y => g (r, y)) (t - r) x
  have hj : Measurable J := by
    have harg : Measurable (fun p : ℝ × ℝ => (t - p.1, x, p.2)) := by fun_prop
    exact ((measurable_freeOUReferenceKernel.comp harg).mul hg).stronglyMeasurable.integral_prod_right'.measurable
  have hrow (r : ℝ) (hr : r ∈ Ioo 0 t) :
      Integrable (fun y => freeOUReferenceKernel (t - r) x y * g (r, y))
        pointSourceStandardGaussian ∧ |J r| ≤ C * ouFreeAction f t x := by
    have htr := sub_pos.mpr hr.2
    have ha : Measurable (fun y : ℝ => (t - r, x, y)) := by fun_prop
    have hh : Measurable (fun y => freeOUReferenceKernel (t - r) x y * g (r, y)) :=
      (measurable_freeOUReferenceKernel.comp ha).mul (hg.comp (measurable_const.prodMk measurable_id))
    have hb' (y : ℝ) : |freeOUReferenceKernel (t - r) x y * g (r, y)| ≤
        C * (freeOUReferenceKernel (t - r) x y * ouFreeAction f r y) := by
      rw [abs_mul, abs_of_nonneg (freeOUReferenceKernel_pos htr x y).le]
      exact (mul_le_mul_of_nonneg_left (hb r hr y) (freeOUReferenceKernel_pos htr x y).le).trans_eq (by ring)
    have hdom := (ouFreeAction_comp hf hfi hf₀ htr hr.1 x).1.const_mul C
    have hi := hdom.mono' hh.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact hb' y)
    refine ⟨hi, abs_integral_le_integral_abs.trans ((integral_mono hi.abs hdom hb').trans_eq ?_)⟩
    rw [integral_const_mul]
    change C * ouFreeAction (ouFreeAction f r) (t - r) x = _
    rw [(ouFreeAction_comp hf hfi hf₀ htr hr.1 x).2, sub_add_cancel]
  refine ⟨fun r hr => (hrow r hr).1, ?_⟩
  exact (integrableOn_const (C := C * ouFreeAction f t x) (by simp [Real.volume_Ioo])).mono'
    hj.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
      simpa only [Real.norm_eq_abs] using (hrow r hr).2)

private theorem ofReal_logOU_nonneg_source {A : ℝ → ℝ}
    {w : ℝ × ℝ → ℝ} {t x : ℝ}
    (hA₀ : ∀ y, 0 ≤ A y) (hw₀ : ∀ r y, 0 ≤ w (r, y))
    (hI : ∀ r ∈ Ioo 0 t, Integrable (fun y => freeOUReferenceKernel (t - r) x y * (A y * w (r, y)))
      pointSourceStandardGaussian)
    (hJ : IntegrableOn (fun r => ouFreeAction (fun y => A y * w (r, y)) (t - r) x) (Ioo 0 t)) :
    ENNReal.ofReal (∫ r in Ioo 0 t, ouFreeAction (fun y => A y * w (r, y)) (t - r) x) =
      ouNNVolterra (fun y => ENNReal.ofReal (A y)) (fun r y => ENNReal.ofReal (w (r, y))) t x := by
  have hpos (r : ℝ) : 0 ≤ᵐ[pointSourceStandardGaussian] fun y =>
      freeOUReferenceKernel (t - r) x y * (A y * w (r, y)) :=
    ae_of_all _ fun y => mul_nonneg (by
      unfold freeOUReferenceKernel
      exact div_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
      (mul_nonneg (hA₀ _) (hw₀ _ _))
  rw [ofReal_integral_eq_lintegral_ofReal hJ
    ((ae_restrict_mem measurableSet_Ioo).mono fun r _ => integral_nonneg_of_ae (hpos r))]
  unfold ouNNVolterra
  refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_)
  change ENNReal.ofReal (∫ y, freeOUReferenceKernel (t - r) x y * (A y * w (r, y))
    ∂pointSourceStandardGaussian) = _
  rw [ofReal_integral_eq_lintegral_ofReal (hI r hr) (hpos r)]
  unfold ouNNApply ouNNFree ouNNBonus
  exact lintegral_congr fun y => by
    rw [ENNReal.ofReal_mul (freeOUReferenceKernel_pos (sub_pos.mpr hr.2) x y).le,
      ENNReal.ofReal_mul (hA₀ y), mul_assoc]

/-- The Gaussian L² norm of the actual finite/infinite difference decays
with rate `ell - e` on every slab where its scaled killing is
within `e` of the stationary profile. The hypothesis is
discharged by the uniform finite-strength convergence above a threshold. -/
theorem pointSource_difference_relative_norm_decay {F : ℝ → ℝ} (hF : Continuous F)
    {B C d ell : ℝ} (hFB : ∀ x, F x ∈ Icc 0 B) (hd : 1 / 4 < d)
    (hbar : ∀ x, 0 ≤ F x ∧ F x ≤ pointSourceGaussianBarrier C d 1 x)
    (hconv : ∀ e > (0 : ℝ), ∃ N : ℕ, ∀ {q : ℝ}, (N : ℝ) ≤ q →
        ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v → ∀ x, F x - v (1, x) ∈ Icc 0 e)
    (hNorm : ∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ)))
    {q : ℝ} (hq : 0 ≤ q) {v : ℝ × ℝ → ℝ} (hv : IsPointSourceLimit q 0 v)
    {l T e : ℝ} (hT : 0 < T) (he : 0 ≤ e) (heB : e ≤ B)
    (hlate : ∀ r ∈ Ioo 0 T, ∀ y, F y - e ≤
      (Real.exp (l + r) * (infinitePointSource F (Real.exp (l + r), Real.sqrt (Real.exp (l + r)) * y) +
        v (Real.exp (l + r), Real.sqrt (Real.exp (l + r)) * y))) / 2) :
    let W := fun p => infinitePointSource F p - v p
    let f := logarithmicHeatProfile W (Real.exp l)
    let g := logarithmicHeatProfile W (Real.exp (l + T))
    ∃ hf : MemLp f 2 pointSourceStandardGaussian, ∃ hg : MemLp g 2 pointSourceStandardGaussian,
      ‖hg.toLp g‖ ≤ Real.exp ((e - ell) * T) * ‖hf.toLp f‖ := by
  let U := infinitePointSource F
  let W := fun p => U p - v p
  let H (r y : ℝ) := logarithmicHeatProfile W (Real.exp (l + r)) y
  let κ := B - e
  have hκ : 0 ≤ κ := sub_nonneg.mpr heB
  let w : ℝ × ℝ → ℝ := fun p => Real.exp (κ * (l + p.1)) * H p.1 p.2
  let f (y : ℝ) := w (0, y)
  let A (r y : ℝ) := Real.exp (l + r) *
    (U (Real.exp (l + r), Real.sqrt (Real.exp (l + r)) * y) +
      v (Real.exp (l + r), Real.sqrt (Real.exp (l + r)) * y)) / 2
  let D (y : ℝ) := B - F y
  have hB : 0 ≤ B := (hFB 0).1.trans (hFB 0).2
  have hD (y : ℝ) : D y ∈ Icc 0 B := ⟨sub_nonneg.mpr (hFB y).2, sub_le_self _ (hFB y).1⟩
  have hDm : Measurable D := measurable_const.sub hF.measurable
  have hU : Measurable U :=
    (hF.measurable.comp (measurable_snd.div (Real.continuous_sqrt.measurable.comp measurable_fst))).div
      measurable_fst
  have hW := hU.sub hv.1
  have harg : Measurable (fun p : ℝ × ℝ =>
      (Real.exp (l + p.1), Real.sqrt (Real.exp (l + p.1)) * p.2)) := by fun_prop
  have hHm : Measurable (fun p : ℝ × ℝ => H p.1 p.2) := by
    unfold H logarithmicHeatProfile
    have hs : Measurable (fun p : ℝ × ℝ => Real.sqrt (Real.exp (l + p.1))) := by fun_prop
    exact (hs.mul (hW.comp harg)).div
      ((continuous_heatKernel zero_lt_one).measurable.comp measurable_snd)
  have hwm : Measurable w := (by fun_prop : Measurable (fun p : ℝ × ℝ =>
    Real.exp (κ * (l + p.1)))).mul hHm
  have hfm : Measurable f := hwm.comp (measurable_const.prodMk measurable_id)
  have hAm : Measurable (fun p : ℝ × ℝ => A p.1 p.2) := by
    have hm : Measurable (fun p : ℝ × ℝ => Real.exp (l + p.1)) := by fun_prop
    exact (hm.mul ((hU.add hv.1).comp harg)).div_const 2
  have hH (r : ℝ) : MemLp (H r) 2 pointSourceStandardGaussian :=
    memLp_pointSource_difference_relative hF hd hbar hconv hq hv (Real.exp_pos _)
  have hfLp : MemLp f 2 pointSourceStandardGaussian := by
    change MemLp (fun y => Real.exp (κ * (l + 0)) * H 0 y) 2 pointSourceStandardGaussian
    exact (hH 0).const_mul _
  have hfi : Integrable f pointSourceStandardGaussian := hfLp.integrable (by norm_num)
  have hnon (r y : ℝ) : 0 ≤ H r y := by
    apply div_nonneg _ (heatKernel_nonneg _ _)
    exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr
      (finitePointSource_le_infinite hconv hq hv (Real.exp_pos _) _))
  have hw₀ (r y : ℝ) : 0 ≤ w (r, y) := mul_nonneg (Real.exp_pos _).le (hnon r y)
  have hf₀ (y : ℝ) : 0 ≤ f y := hw₀ 0 y
  have hA (r y : ℝ) : A r y ∈ Icc 0 B := by
    let s := Real.exp (l + r)
    let a := Real.sqrt s
    have hs : 0 < s := Real.exp_pos _
    have ha : 0 < a := Real.sqrt_pos.mpr hs
    have hex : U (s, a * y) = F y / s := by
      change F (a * y / a) / s = _
      rw [mul_div_cancel_left₀ _ ha.ne']
    have hV := (hv.2.1 s hs (a * y)).1
    have hu := finitePointSource_le_infinite hconv hq hv hs (a * y)
    change s * (U (s, a * y) + v (s, a * y)) / 2 ∈ Icc 0 B
    rw [mul_add]
    have hU' : s * U (s, a * y) = F y := by rw [hex]; field_simp
    rw [hU']
    have hh := mul_le_mul_of_nonneg_left hu hs.le
    rw [hU'] at hh
    exact ⟨div_nonneg (add_nonneg (hFB y).1 (mul_nonneg hs.le hV)) (by norm_num),
      by linarith [(hFB y).2]⟩
  let K := Real.exp (κ * T)
  have hfree (r : ℝ) (hr : r ∈ Ioc 0 T) (x : ℝ) :
      w (r, x) ≤ K * ouFreeAction f r x := by
    let a := Real.exp l
    let s := Real.exp (l + r)
    have ha : 0 < a := Real.exp_pos _
    have has : a < s := Real.exp_lt_exp.mpr (by linarith [hr.1])
    have hs : 0 < s := Real.exp_pos _
    have hp := pointSource_difference_le_heatFlow hF hFB hconv hq hv ha has (Real.sqrt s * x)
    change W (s, Real.sqrt s * x) ≤ heatFlow (fun y => W (a, y)) (s - a) (Real.sqrt s * x) at hp
    have hy := heatFlow_logarithmic_conjugation (fun y => W (a, y)) ha has x
    rw [show Real.log a = l from Real.log_exp _, show Real.log s = l + r from Real.log_exp _,
      add_sub_cancel_left] at hy
    have hh : H r x ≤ ouFreeAction (H 0) r x := by
      change Real.sqrt s * W (s, Real.sqrt s * x) / heatKernel 1 x ≤ _
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))
        (heatKernel_nonneg _ _)).trans_eq ?_
      rw [hy]
      simp only [ouFreeAction, H, logarithmicHeatProfile, add_zero, a]
    have hfP : ouFreeAction f r x = Real.exp (κ * l) * ouFreeAction (H 0) r x := by
      unfold ouFreeAction
      simp_rw [show f = (fun y => Real.exp (κ * l) * H 0 y) from funext fun y => by simp [f, w],
        mul_left_comm (freeOUReferenceKernel r x _) (Real.exp (κ * l)) _]
      rw [integral_const_mul]
    have hP : 0 ≤ ouFreeAction (H 0) r x := ouFreeAction_nonneg (ae_of_all _ (hnon 0)) hr.1 _
    have hE : Real.exp (κ * (l + r)) ≤ K * Real.exp (κ * l) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hr.2 hκ])
    change Real.exp (κ * (l + r)) * H r x ≤ _
    rw [hfP, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hE hP)
  let fN (y : ℝ) := ENNReal.ofReal (f y)
  let wN (r y : ℝ) := ENNReal.ofReal (w (r, y))
  let Dn (y : ℝ) := ENNReal.ofReal (D y)
  have hsub (t : ℝ) (ht : t ∈ Ioc 0 T) (x : ℝ) :
      wN t x ≤ ouNNApply (ouNNFree t) fN x + ouNNVolterra Dn wN t x := by
    let g (p : ℝ × ℝ) := (κ - A p.1 p.2) * w p
    let j (p : ℝ × ℝ) := D p.2 * w p
    have hmG : Measurable g := (measurable_const.sub hAm).mul hwm
    have hmJ : Measurable j := (hDm.comp measurable_snd).mul hwm
    have hJ (v : ℝ) (hv : v ∈ Ioo 0 t) : v ∈ Ioc 0 T := ⟨hv.1, hv.2.le.trans ht.2⟩
    have hgj (v : ℝ) (hv : v ∈ Ioo 0 t) (y : ℝ) : g (v, y) ≤ j (v, y) := by
      change (κ - A v y) * w (v, y) ≤ D y * w (v, y)
      apply mul_le_mul_of_nonneg_right _ (hw₀ _ _)
      have h := hlate v ⟨hv.1, hv.2.trans_le ht.2⟩ y
      change F y - e ≤ A v y at h
      dsimp only [D, κ]
      linarith
    have hgBd (v : ℝ) (hv : v ∈ Ioo 0 t) (y : ℝ) :
        |g (v, y)| ≤ ((κ + B) * K) * ouFreeAction f v y := by
      have hp := hA v y
      have hκA : |κ - A v y| ≤ κ + B := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
      change |(κ - A v y) * w (v, y)| ≤ _
      rw [abs_mul, abs_of_nonneg (hw₀ v y), mul_assoc]
      exact mul_le_mul hκA (hfree v (hJ v hv) y) (hw₀ _ _) (add_nonneg hκ hB)
    have hjBd (v : ℝ) (hv : v ∈ Ioo 0 t) (y : ℝ) :
        |j (v, y)| ≤ (B * K) * ouFreeAction f v y := by
      change |D y * w (v, y)| ≤ _
      rw [abs_of_nonneg (mul_nonneg (hD y).1 (hw₀ _ _)), mul_assoc]
      exact mul_le_mul (hD y).2 (hfree v (hJ v hv) y) (hw₀ _ _) hB
    obtain ⟨hgi, hgI⟩ := integrable_logOU_source hfm hfi hf₀ hmG hgBd x
    obtain ⟨hji, hjI⟩ := integrable_logOU_source hfm hfi hf₀ hmJ hjBd x
    have hle := integral_mono_ae hgI hjI ((ae_restrict_mem measurableSet_Ioo).mono fun v hv =>
      integral_mono (hgi v hv) (hji v hv) (fun y =>
        mul_le_mul_of_nonneg_left (hgj v hv y) (freeOUReferenceKernel_pos (sub_pos.mpr hv.2) x y).le))
    have heq := pointSource_difference_logarithmic_integratingFactor hF hFB hconv hq hv
      (l := l) (r := l + t) (by linarith [ht.1]) κ x
    have hshift (k : ℝ → ℝ) :
        (∫ v in Ioo l (l + t), k v) = ∫ v in Ioo 0 t, k (l + v) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [ht.1]),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_comp_add_left, add_zero]
    simp only at heq
    rw [hshift] at heq
    have hehe : w (t, x) = ouFreeAction f t x + ∫ v in Ioo 0 t,
        ouFreeAction (fun y => g (v, y)) (t - v) x := by
      have harg (v : ℝ) : l + t - (l + v) = t - v := by ring
      simpa only [ouFreeAction, f, w, H, A, g, U, W, add_zero, add_sub_cancel_left,
        ← mul_div_assoc, harg] using heq
    have hposJ : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] (fun r =>
        ouFreeAction (fun y => j (r, y)) (t - r) x) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
        ouFreeAction_nonneg (ae_of_all _ fun y => mul_nonneg (hD y).1 (hw₀ _ _))
          (sub_pos.mpr hr.2) x
    change ENNReal.ofReal (w (t, x)) ≤ _
    rw [← ofReal_ouFreeAction hfi (ae_of_all _ hf₀) ht.1 x,
      ← ofReal_logOU_nonneg_source (fun y => (hD y).1) hw₀ hji hjI,
      ← ENNReal.ofReal_add (ouFreeAction_nonneg (ae_of_all _ hf₀) ht.1 x)
        (integral_nonneg_of_ae hposJ)]
    exact ENNReal.ofReal_le_ofReal (hehe ▸ add_le_add_left hle _)
  have hcomp (x : ℝ) : wN T x ≤
      ENNReal.ofReal (Real.exp (B * T)) * ouNNApply (ouNNKilled F B T) fN x := by
    rw [← ouNNBonusSolution_eq_killed hF.measurable hFB hfm.ennreal_ofReal hT]
    refine ouNNVolterra_subsolution_le hDm.ennreal_ofReal hfm.ennreal_ofReal hB
      (fun y => ENNReal.ofReal_le_ofReal (hD y).2) (measurable_ouNNBonusSolution hDm hfm.ennreal_ofReal)
      (C := ENNReal.ofReal K) ENNReal.ofReal_ne_top (fun t ht x => ?_) (fun t ht x => ?_)
      hsub (fun t _ => ouNNBonusSolution_mild hDm hB hD hfm.ennreal_ofReal t)
      ⟨hT, le_rfl⟩ x
    · rw [← ofReal_ouFreeAction hfi (ae_of_all _ hf₀) ht.1 x]
      exact ENNReal.ofReal_ne_top
    · rw [← ofReal_ouFreeAction hfi (ae_of_all _ hf₀) ht.1 x, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (hfree t ht x)
  -- Convert the pointwise comparison to a Gaussian Hilbert-space estimate.
  let hf := hH 0
  let hg := hH T
  let P := ouKilledL2Operator hF.measurable hFB hT (hf.toLp (H 0))
  have hP (x : ℝ) :
      0 ≤ ∫ y, ouKilledReferenceKernel F B T x y * H 0 y ∂pointSourceStandardGaussian :=
    integral_nonneg fun y => mul_nonneg
      ((mul_nonneg (Real.exp_pos _).le (freeOUReferenceKernel_pos hT x y).le).trans
        (ouKilledReferenceKernel_bounds hF.measurable hFB hT x y).1) (hnon _ _)
  have hbound (x : ℝ) : H T x ≤ Real.exp (e * T) *
      ∫ y, ouKilledReferenceKernel F B T x y * H 0 y ∂pointSourceStandardGaussian := by
    have h := hcomp x
    rw [← ofReal_ouKilledAction hF.measurable hFB hfLp (ae_of_all _ hf₀) hT x,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun y => mul_nonneg
        ((mul_nonneg (Real.exp_pos _).le (freeOUReferenceKernel_pos hT x y).le).trans
          (ouKilledReferenceKernel_bounds hF.measurable hFB hT x y).1) (hf₀ _)))).mp h
    change Real.exp (κ * (l + T)) * H T x ≤ Real.exp (B * T) *
      ∫ y, ouKilledReferenceKernel F B T x y * f y ∂pointSourceStandardGaussian at h'
    have hfEq (y : ℝ) : f y = Real.exp (κ * l) * H 0 y := by simp [f, w]
    simp_rw [hfEq, mul_left_comm (ouKilledReferenceKernel F B T x _) (Real.exp (κ * l)) _,
      integral_const_mul] at h'
    apply le_of_mul_le_mul_left _ (Real.exp_pos (κ * (l + T)))
    have hex : Real.exp (κ * (l + T)) * Real.exp (e * T) =
        Real.exp (B * T) * Real.exp (κ * l) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [κ]
      ring
    rw [← mul_assoc, hex, mul_assoc]
    exact h'
  have hp : ∀ᵐ x ∂pointSourceStandardGaussian,
      P x = ∫ y, ouKilledReferenceKernel F B T x y * H 0 y ∂pointSourceStandardGaussian := by
    filter_upwards [ouKilledL2Operator_apply_ae hF.measurable hFB hT (hf.toLp (H 0))] with x hx
    rw [show P x = _ from hx]
    exact integral_congr_ae (hf.coeFn_toLp.mono fun y hy => by
      change ouKilledReferenceKernel F B T x y * (hf.toLp (H 0)) y =
        ouKilledReferenceKernel F B T x y * H 0 y
      rw [hy])
  have hn : ‖hg.toLp (H T)‖ ≤ Real.exp (e * T) * ‖P‖ := by
    apply norm_gaussianL2_le_of_ae_bound (Real.exp_pos _).le
    filter_upwards [hp, hg.coeFn_toLp] with x hx hx'
    rw [hx, hx', abs_of_nonneg (hnon _ _), abs_of_nonneg (hP x)]
    exact hbound x
  have hTop : ‖ouKilledL2Operator hF.measurable hFB hT‖ = Real.exp (-ell * T) := by
    have h := hNorm (⟨T, hT.le⟩ : ℝ≥0)
    rwa [ouKilledL2Semigroup_of_pos hF.measurable hFB (show 0 < ((⟨T, hT.le⟩ : ℝ≥0) : ℝ) from hT)] at h
  have hPnorm : ‖P‖ ≤ Real.exp (-ell * T) * ‖hf.toLp (H 0)‖ := by
    simpa only [hTop] using (ouKilledL2Operator hF.measurable hFB hT).le_opNorm (hf.toLp (H 0))
  have heq : Real.exp (e * T) * (Real.exp (-ell * T) * ‖hf.toLp (H 0)‖) =
      Real.exp ((e - ell) * T) * ‖hf.toLp (H 0)‖ := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hnorm := hn.trans (mul_le_mul_of_nonneg_left hPnorm (Real.exp_pos _).le)
  rw [heq] at hnorm
  have h0 : H 0 = logarithmicHeatProfile W (Real.exp l) := by simp [H]
  change ∃ hf' : MemLp (logarithmicHeatProfile W (Real.exp l)) 2 pointSourceStandardGaussian,
    ∃ hg' : MemLp (H T) 2 pointSourceStandardGaussian, ‖hg'.toLp (H T)‖ ≤
      Real.exp ((e - ell) * T) * ‖hf'.toLp (logarithmicHeatProfile W (Real.exp l))‖
  rw [← h0]
  exact ⟨hf, hg, hnorm⟩

end SBM
