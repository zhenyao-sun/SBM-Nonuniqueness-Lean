import SBM.OrnsteinUhlenbeckGaussian

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SBM

/-- The law at a single interior time of a free OU bridge with positive
increments (s,t), start (x), and end (y). -/
noncomputable def ouBridgeMarginal (s t x y : ℝ) : Measure ℝ :=
  pointSourceStandardGaussian.withDensity (fun z =>
    ENNReal.ofReal (freeOUReferenceKernel s x z * freeOUReferenceKernel t z y /
      freeOUReferenceKernel (s + t) x y))

private theorem ouDensity_mul_gaussian_bridge {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y z : ℝ) :
    ouDensity s x z * ouDensity t z y =
      ouDensity (s + t) x y *
        heatKernel (ouVariance s * ouVariance t / ouVariance (s + t))
          (z - (ouVariance t * (ouMean s * x) + ouVariance s * ouMean t * y) /
            ouVariance (s + t)) := by
  let a := ouMean t
  let b := ouMean s * x
  let v := ouVariance s
  let w := ouVariance t
  let V := v * a ^ 2 + w
  have hv : 0 < v := ouVariance_pos hs
  have hw : 0 < w := ouVariance_pos ht
  have hV : 0 < V := by dsimp [V]; positivity
  have hc : 0 < v * w / V := by positivity
  rw [ouDensity, ouDensity, ouDensity, ouVariance_add, ouMean_add]
  change heatKernel v (z - b) * heatKernel w (y - a * z) =
    heatKernel V (y - ouMean s * a * x) *
      heatKernel (v * w / V) (z - (w * b + v * a * y) / V)
  rw [show ouMean s * a * x = a * b by dsimp [b]; ring]
  have hn : Real.sqrt (2 * Real.pi * v) * Real.sqrt (2 * Real.pi * w) =
      Real.sqrt (2 * Real.pi * V) * Real.sqrt (2 * Real.pi * (v * w / V)) := by
    rw [← Real.sqrt_mul (show 0 ≤ 2 * Real.pi * v by positivity),
      ← Real.sqrt_mul (show 0 ≤ 2 * Real.pi * V by positivity)]
    congr 1
    field_simp [hV.ne']
  have he : -(z - b) ^ 2 / (2 * v) + -(y - a * z) ^ 2 / (2 * w) =
      -(y - a * b) ^ 2 / (2 * V) +
        -(z - (w * b + v * a * y) / V) ^ 2 / (2 * (v * w / V)) := by
    field_simp [hv.ne', hw.ne', hV.ne']
    dsimp [V]
    ring
  simp only [heatKernel, if_pos hv, if_pos hw, if_pos hV, if_pos hc]
  calc
    _ = (Real.sqrt (2 * Real.pi * v) * Real.sqrt (2 * Real.pi * w))⁻¹ *
        Real.exp (-(z - b) ^ 2 / (2 * v) + -(y - a * z) ^ 2 / (2 * w)) := by
          rw [Real.exp_add, mul_inv_rev]
          ring
    _ = _ := by rw [hn, he, Real.exp_add, mul_inv_rev]; ring

/-- The bridge marginal has the endpoint-dependent Gaussian mean and
endpoint-independent variance given by conditioning the OU transitions. -/
theorem ouBridgeMarginal_eq_gaussianReal {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    ouBridgeMarginal s t x y =
      gaussianReal
        ((ouVariance t * (ouMean s * x) + ouVariance s * ouMean t * y) / ouVariance (s + t))
        ⟨ouVariance s * ouVariance t / ouVariance (s + t),
          (div_pos (mul_pos (ouVariance_pos hs) (ouVariance_pos ht))
            (ouVariance_pos (add_pos hs ht))).le⟩ := by
  let v := ouVariance s * ouVariance t / ouVariance (s + t)
  let b := (ouVariance t * (ouMean s * x) + ouVariance s * ouMean t * y) / ouVariance (s + t)
  have hv : 0 < v :=
    div_pos (mul_pos (ouVariance_pos hs) (ouVariance_pos ht)) (ouVariance_pos (add_pos hs ht))
  have hv₀ : (⟨v, hv.le⟩ : ℝ≥0) ≠ 0 := by
    intro h
    exact hv.ne' (congrArg (fun w : ℝ≥0 => (w : ℝ)) h)
  change ouBridgeMarginal s t x y = gaussianReal b ⟨v, hv.le⟩
  rw [ouBridgeMarginal, pointSourceStandardGaussian, gaussianReal_of_var_ne_zero _ (by norm_num),
    gaussianReal_of_var_ne_zero _ hv₀]
  have hm₁ : Measurable (fun z : ℝ => (s, x, z)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm₂ : Measurable (fun z : ℝ => (t, z, y)) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hm : Measurable (fun z => ENNReal.ofReal
      (freeOUReferenceKernel s x z * freeOUReferenceKernel t z y /
        freeOUReferenceKernel (s + t) x y)) :=
    (((measurable_freeOUReferenceKernel.comp hm₁).mul
      (measurable_freeOUReferenceKernel.comp hm₂)).div_const _).ennreal_ofReal
  rw [← withDensity_mul _ (measurable_gaussianPDF _ _) hm]
  congr 1
  funext z
  have h₁ : heatKernel 1 (0 - z) = gaussianPDFReal 0 1 z :=
    heatKernel_sub_eq_gaussianPDFReal zero_lt_one 0 z
  have h₂ := heatKernel_sub_eq_gaussianPDFReal hv b z
  rw [zero_sub, heatKernel_neg] at h₁
  rw [show b - z = -(z - b) by ring, heatKernel_neg] at h₂
  simp only [Pi.mul_apply, gaussianPDF, ← h₁, ← h₂, ← ENNReal.ofReal_mul (heatKernel_nonneg _ _)]
  congr 1
  simp only [freeOUReferenceKernel_eq_density]
  have hq : 0 < ouDensity (s + t) x y := heatKernel_pos (ouVariance_pos (add_pos hs ht)) _
  calc
    _ = ouDensity s x z * ouDensity t z y / ouDensity (s + t) x y := by
      field_simp [(heatKernel_pos zero_lt_one z).ne',
        (heatKernel_pos zero_lt_one y).ne', hq.ne']
    _ = _ := by
      rw [ouDensity_mul_gaussian_bridge hs ht]
      change ouDensity (s + t) x y * heatKernel v (z - b) /
        ouDensity (s + t) x y = _
      field_simp [hq.ne']

theorem isProbabilityMeasure_ouBridgeMarginal {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    IsProbabilityMeasure (ouBridgeMarginal s t x y) := by
  rw [ouBridgeMarginal_eq_gaussianReal hs ht]
  infer_instance

end SBM
