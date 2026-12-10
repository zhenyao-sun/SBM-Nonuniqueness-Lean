import SBM.OrnsteinUhlenbeckKillingSeries
import SBM.PointSourceStrengthProfile

open MeasureTheory Set

namespace SBM

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

/-- The unweighted relative OU kernel is square integrable for every
strictly positive time. -/
theorem integrable_sq_freeOUReferenceKernel {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℝ × ℝ => freeOUReferenceKernel t p.1 p.2 ^ 2)
      (pointSourceStandardGaussian.prod pointSourceStandardGaussian) := by
  let k := freeOUReferenceKernel
  have hmap : Measurable (fun p : ℝ × ℝ => (t, p)) :=
    measurable_const.prodMk measurable_id
  have hm : Measurable (fun p : ℝ × ℝ => k t p.1 p.2 ^ 2) :=
    (measurable_freeOUReferenceKernel.comp hmap).pow_const 2
  have hi (x : ℝ) : Integrable (fun y => k t x y ^ 2) pointSourceStandardGaussian := by
    refine (integrable_freeOUReferenceKernel_mul ht ht x x).congr (ae_of_all _ fun y => ?_)
    change k t x y * k t y x = k t x y ^ 2
    dsimp only [k]
    rw [freeOUReferenceKernel_symm ht y x, pow_two]
  have he (x : ℝ) : (∫ y, ‖k t x y ^ 2‖ ∂pointSourceStandardGaussian) = k (t + t) x x := by
    simp_rw [Real.norm_of_nonneg (sq_nonneg (k t x _)), pow_two]
    calc
      _ = ∫ y, k t x y * k t y x ∂pointSourceStandardGaussian := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change k t x y * k t x y = k t x y * k t y x
          dsimp only [k]
          rw [freeOUReferenceKernel_symm ht y x]
      _ = _ := integral_freeOUReferenceKernel_mul ht ht x x
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ hi, ?_⟩
  simp_rw [he]
  apply (integrable_pointSourceStandardGaussian_iff _).mpr
  have ha : 0 < 1 - Real.exp (-t) := ouVariance_pos ht
  have hg : Integrable (heatKernel (ouVariance (t + t))) := by
    simpa only [zero_sub, heatKernel_neg] using
      integrable_heatKernel_sub (ouVariance_pos (add_pos ht ht)) (0 : ℝ)
  refine (hg.comp_mul_left' ha.ne').congr (ae_of_all _ fun x => ?_)
  dsimp [k, freeOUReferenceKernel_eq_density, ouDensity]
  have hmean : ouMean (t + t) = Real.exp (-t) := by unfold ouMean; congr 1; ring
  rw [hmean, show (1 - Real.exp (-t)) * x = x - Real.exp (-t) * x by ring]
  field_simp [(heatKernel_pos zero_lt_one x).ne']

/-- The bounded-killing kernel is square integrable on the Gaussian product
space, with the squared norm dominated by the exact free kernel value. -/
theorem ouKilledReferenceKernel_memLp_two {F : ℝ → ℝ} (hF : Measurable F)
    {B : ℝ} (hFB : ∀ z, F z ∈ Icc 0 B) {t : ℝ} (ht : 0 < t) :
    MemLp (fun p : ℝ × ℝ => ouKilledReferenceKernel F B t p.1 p.2) 2
        (pointSourceStandardGaussian.prod pointSourceStandardGaussian) ∧
      (∫ p : ℝ × ℝ, ouKilledReferenceKernel F B t p.1 p.2 ^ 2
          ∂(pointSourceStandardGaussian.prod pointSourceStandardGaussian)) ≤
        (1 - Real.exp (-t))⁻¹ := by
  have hmap : Measurable (fun p : ℝ × ℝ => (t, p)) :=
    measurable_const.prodMk measurable_id
  have hm : Measurable (fun p : ℝ × ℝ => ouKilledReferenceKernel F B t p.1 p.2) :=
    Measurable.comp
      (g := fun p : ℝ × ℝ × ℝ => ouKilledReferenceKernel F B p.1 p.2.1 p.2.2)
      (f := fun p : ℝ × ℝ => (t, p)) (measurable_ouKilledReferenceKernel (F := F) hF hFB) hmap
  have hp (p : ℝ × ℝ) : ouKilledReferenceKernel F B t p.1 p.2 ^ 2 ≤
      freeOUReferenceKernel t p.1 p.2 ^ 2 := by
    obtain ⟨h₀, h₁⟩ := ouKilledReferenceKernel_bounds hF hFB ht p.1 p.2
    exact pow_le_pow_left₀ (le_trans (mul_nonneg (Real.exp_pos _).le
      (freeOUReferenceKernel_pos ht _ _).le) h₀) h₁ 2
  have hi := integrable_sq_freeOUReferenceKernel ht
  have hg := hi.mono' (hm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg (ouKilledReferenceKernel F B t p.1 p.2))]
      exact hp p)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hg, ?_⟩
  calc
    _ ≤ ∫ p : ℝ × ℝ, freeOUReferenceKernel t p.1 p.2 ^ 2
      ∂(pointSourceStandardGaussian.prod pointSourceStandardGaussian) := integral_mono hg hi hp
    _ = _ := by rw [integral_prod _ hi, integral_sq_freeOUReferenceKernel ht]

/-- The monotone point-source profile from the archived route qualifies as
a bounded potential for the constructed relative kernel. -/
theorem exists_pointSourceProfile_boundedOUKilling {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2) :
    ∃ B > (0 : ℝ), ∃ V : ℕ → ℝ × ℝ → ℝ, ∃ F : ℝ → ℝ,
      (∀ n : ℕ, IsPointSourceLimit (n : ℝ) 0 (V n)) ∧ Measurable F ∧
      (∀ x, F x ∈ Icc 0 B ∧ Filter.Tendsto (fun n => V n (1, x)) Filter.atTop (nhds (F x))) ∧
      ∀ t > 0, ∀ x y, ouKilledReferenceKernel F B t x y ∈ Icc
        (Real.exp (-(B * t)) * freeOUReferenceKernel t x y) (freeOUReferenceKernel t x y) := by
  obtain ⟨B, hB, V, F, hV, hm, hF⟩ := exists_monotone_pointSourceProfile hd hd'
  have hbound (x : ℝ) : F x ∈ Icc 0 B := by
    refine ⟨(hF x).2.2.1, (hF x).2.2.2.trans ?_⟩
    unfold pointSourceGaussianBarrier
    simp only [div_one]
    exact mul_le_of_le_one_right hB.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sq_nonneg x)))
  exact ⟨B, hB, V, F, hV, hm, fun x => ⟨hbound x, (hF x).2.1⟩,
    fun _ ht x y => ouKilledReferenceKernel_bounds hm hbound ht x y⟩

end SBM
