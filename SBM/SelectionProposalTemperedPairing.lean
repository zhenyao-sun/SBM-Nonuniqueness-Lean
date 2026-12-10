import SBM.SelectionPointStrength
import SBM.SelectionTwoTimeLaplace
import SBM.SelectionFiniteKernelComparison

open MeasureTheory Set Filter
open scoped Topology

namespace SBM.SelectionProposalPhysicalMoments

open SBM.SelectionPointStrength SBM.SelectionTwoTimeLaplace SBM.SelectionLimit
open SBM.SelectionFiniteKernelComparison SBM.SelectionFinitePointMild SBM.SelectionScreenedVariance

/-- Differentiating a point-source Laplace pairing against a tempered
profile needs only the Gaussian-weighted moment of that profile. The
pointwise strength quotient is dominated by the free Gaussian. -/
theorem pointSource_tempered_test_derivative {q u y : ℝ} (hq : 0 ≤ q) (hu : 0 < u)
    {V : ℝ → ℝ × ℝ → ℝ} (hV : ∀ r ≥ q, IsPointSourceLimit r y (V r))
    (w : WeightedProfile) :
    HasDerivWithinAt (fun r => ∫ z, fieldValue w z * V r (u,z))
      (∫ z, kernelOn (V q) 0 u y z * fieldValue w z) (Ici q) q := by
  let l : Filter ℝ := 𝓝[Ici q \ {q}] q
  let A := fun r p => -((V r p + V q p)/2)
  let F := fun r z => fieldValue w z * ((V r (u,z)-V q (u,z))/(r-q))
  let M := (q+1)*kernelConstant
  have hM : 0 ≤ M := by dsimp [M,kernelConstant]; positivity
  have hr : ∀ᶠ r in l, q ≤ r ∧ r ≠ q ∧ r ≤ q+1 := by
    have hset : ∀ᶠ r in l, r ∈ Ici q \ {q} := self_mem_nhdsWithin
    have hnear : ∀ᶠ r in l, r < q+1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (by linarith : q < q+1)
    exact (hset.and hnear).mono fun _ ⟨h₁,h₂⟩ => ⟨h₁.1,h₁.2,h₂.le⟩
  have hcap (r : ℝ) (hr : q ≤ r) (hnear : r ≤ q+1) (s : ℝ) (hs : 0 < s) (z : ℝ) :
      |V r (s,z)| ≤ M / Real.sqrt s := by
    have hp := (hV r hr).2.1 s hs z
    rw [abs_of_nonneg hp.1, div_eq_mul_inv, show M = (q+1)*kernelConstant from rfl, mul_assoc]
    change V r (s,z) ≤ (q+1) * ((Real.sqrt (2*Real.pi))⁻¹ * (Real.sqrt s)⁻¹)
    rw [← finiteHeat_kernel_zero_invSqrt hs]
    exact hp.2.trans
      ((mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hs _) (hq.trans hr)).trans
        (mul_le_mul_of_nonneg_right hnear (heatKernel_nonneg _ _)))
  have hcapA (r : ℝ) (hr : q ≤ r) (hnear : r ≤ q+1) (s : ℝ) (hs : 0 < s) (z : ℝ) :
      |A r (s,z)| ≤ M / Real.sqrt s := by
    simp only [A, abs_neg, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    exact (div_le_div_of_nonneg_right ((abs_add_le ..).trans
      (add_le_add (hcap r hr hnear s hs z) (hcap q le_rfl (by linarith) s hs z)))
      (by norm_num)).trans_eq (by ring)
  have hgap (s : ℝ) (hs : 0 < s) (z : ℝ) :
      Tendsto (fun r => V r (s,z)) l (𝓝 (V q (s,z))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have hZero : Tendsto (fun r => |r-q| * heatKernel s (z-y)) l (𝓝 0) := by
      have hc : Continuous (fun r => |r-q| * heatKernel s (z-y)) := by fun_prop
      have ht : Tendsto _ l (𝓝 (|q-q| * heatKernel s (z-y))) := hc.continuousWithinAt
      simpa only [sub_self, abs_zero, zero_mul] using ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZero
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [hr] with r ⟨hr,hne,_⟩
    have h := pointSource_strength_quotient_mem_Icc hq (hq.trans hr) hne
      (hV q le_rfl) (hV r hr) hs z
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
      ((hV q le_rfl).le_of_strength_le (hV r hr) hq hr hs z)), abs_of_nonneg (sub_nonneg.mpr hr)]
    exact (div_le_iff₀ (sub_pos.mpr (lt_of_le_of_ne hr (Ne.symm hne)))).mp h.2 |>.trans_eq (mul_comm ..)
  have hbase : A q = -(V q) := by funext p; dsimp [A]; ring
  have hseries (z : ℝ) : Tendsto (fun r => pointMassHeatSeries (A r) 0 y u z) l
      (𝓝 (kernelOn (V q) 0 u y z)) := by
    rw [kernelOn_eq le_rfl hu, finitePointSourceKilledHeatKernel, ← hbase]
    exact pointMassHeatSeries_zero_tendsto hM
      (hr.mono fun _ h => (((hV _ h.1).1.add (hV q le_rfl).1).div_const 2).neg)
      (hr.mono fun _ h => hcapA _ h.1 h.2.2)
      (fun s hs z => (((hgap s hs z).add tendsto_const_nhds).div_const 2).neg) hu y z
  have hfm : Measurable (fieldValue w) :=
    (continuous_fieldValue.comp (continuous_const.prodMk continuous_id)).measurable
  have hIG : Integrable (fun z => heatKernel u (z-y) * fieldValue w z) := by
    have he (z : ℝ) : heatKernel u (z-y) = heatKernel u (y-z) := by
      rw [← heatKernel_neg u (y-z), neg_sub]
    simpa only [he] using integrable_heatKernel_fieldValue w hu y
  have hLim : Tendsto (fun r => ∫ z, F r z) l
      (𝓝 (∫ z, kernelOn (V q) 0 u y z * fieldValue w z)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => heatKernel u (z-y) * fieldValue w z)
      (hr.mono fun r h => (hfm.mul ((((hV r h.1).1.sub (hV q le_rfl).1).comp
        (measurable_const.prodMk measurable_id)).div_const _)).aestronglyMeasurable)
      (hr.mono fun r h => ae_of_all _ fun z => ?_) hIG (ae_of_all _ fun z => ?_)
    · have h := pointSource_strength_quotient_mem_Icc hq (hq.trans h.1) h.2.1
        (hV q le_rfl) (hV r h.1) hu z
      rw [show F r z = _ from rfl, Real.norm_of_nonneg (mul_nonneg (fieldValue_nonneg _ _) h.1), mul_comm]
      exact mul_le_mul_of_nonneg_right h.2 (fieldValue_nonneg _ _)
    · have ht := (tendsto_const_nhds (x := fieldValue w z)).mul (hseries z)
      rw [mul_comm (kernelOn ..)]
      refine ht.congr' (hr.mono fun r h => ?_)
      exact congrArg (fieldValue w z * ·)
        (pointSource_strength_quotient hq (hq.trans h.1) h.2.1
          (hV q le_rfl) (hV r h.1) hu z).symm
  have hInt (r : ℝ) (hr : q ≤ r) : Integrable (fun z => fieldValue w z * V r (u,z)) :=
    (hIG.const_mul r).mono'
      (hfm.mul ((hV r hr).1.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (ae_of_all _ fun z => by
        have hz := (hV r hr).2.1 u hu z
        rw [Real.norm_of_nonneg (mul_nonneg (fieldValue_nonneg ..) hz.1)]
        exact (mul_le_mul_of_nonneg_left hz.2 (fieldValue_nonneg ..)).trans_eq (by ring))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply hLim.congr'
  filter_upwards [hr] with r h
  have he : F r = fun z => (r-q)⁻¹ *
      (fieldValue w z * V r (u,z) - fieldValue w z * V q (u,z)) := by
    funext z
    dsimp [F]
    rw [div_eq_mul_inv]
    ring
  rw [he, integral_const_mul, integral_sub (hInt r h.1) (hInt q le_rfl),
    slope_def_module, smul_eq_mul]

end SBM.SelectionProposalPhysicalMoments
