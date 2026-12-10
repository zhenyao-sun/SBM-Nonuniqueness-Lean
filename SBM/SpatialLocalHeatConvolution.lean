import SBM.SpatialTestConvolution

open MeasureTheory Set Filter Topology

namespace SBM

private theorem eqOn_openInterval_of_rat {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (h : ∀ r : ℚ, (r : ℝ) ∈ Ioo a b → f r = g r) :
    EqOn f g (Ioo a b) := by
  intro x hx
  have hEq : EqOn f g (range ((↑) : ℚ → ℝ) ∩ Ioo a b) := by
    rintro _ ⟨⟨r, rfl⟩, hr⟩
    exact h r hr
  apply hEq.closure hf hg
  have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  simpa only [inter_comm] using hd.open_subset_closure_inter isOpen_Ioo hx

private theorem continuous_intervalIntegral_spatialTestConvolution
    {u : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hu : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hθ : Continuous θ) (hi : Integrable θ) {M : ℝ} (hB : ∀ t x, |u t x| ≤ M)
    {a b : ℝ} (hab : a ≤ b) :
    Continuous (fun x => ∫ r in a..b, spatialTestConvolution u θ r x) := by
  simp only [intervalIntegral.integral_of_le hab]
  rw [continuous_iff_continuousAt]
  intro x
  have hc := continuous_spatialTestConvolution hu hθ hi hB
  let C := (∫ y, |θ y|) * M
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun y => (hc.comp (continuous_id.prodMk
      (continuous_const (y := y)))).aestronglyMeasurable
  · exact Eventually.of_forall fun y => ae_of_all _ fun r => by
      rw [Real.norm_eq_abs]
      exact abs_spatialTestConvolution_le hθ hi
        (hu.comp (continuous_const.prodMk continuous_id)) (hB r)
  · exact integrableOn_const (by simp [Real.volume_Ioc])
  · exact ae_of_all _ fun r => (hc.comp ((continuous_const (y := r)).prodMk continuous_id)).tendsto x

/-- Rational-time and rational-center weak convolution identities on
an open rectangle imply the real classical heat identity there. -/
theorem spatialTestConvolution_hasDerivAt_of_rational_heat
    {u : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hu : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hθ : ContDiff ℝ 2 θ) (hs : HasCompactSupport θ) {M : ℝ} (hB : ∀ t x, |u t x| ≤ M)
    {a b c d : ℝ}
    (hWeak : ∀ r x : ℚ, (r : ℝ) ∈ Ioo a b → (x : ℝ) ∈ Ioo c d →
      spatialTestConvolution u θ r x =
        spatialTestConvolution u θ a x + (1 / 2 : ℝ) *
          ∫ s in a..(r : ℝ), spatialTestConvolution u (deriv (deriv θ)) s x)
    {t x : ℝ} (ht : t ∈ Ioo a b) (hx : x ∈ Ioo c d) :
    HasDerivAt (fun s => spatialTestConvolution u θ s x)
      (deriv (deriv (spatialTestConvolution u θ t)) x / 2) t := by
  let ψ := deriv θ
  let ζ := deriv ψ
  have hψ : Continuous ψ := by
    simpa only [ψ, iteratedDeriv_succ, iteratedDeriv_zero] using
      hθ.continuous_iteratedDeriv 1 (by decide)
  have hζ : Continuous ζ := by
    simpa only [ζ, ψ, iteratedDeriv_succ, iteratedDeriv_zero] using
      hθ.continuous_iteratedDeriv 2 le_rfl
  have hI := hθ.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have hIζ := hζ.integrable_of_hasCompactSupport (μ := volume) hs.deriv.deriv
  have hcv := continuous_spatialTestConvolution hu hθ.continuous hI hB
  have hcζ := continuous_spatialTestConvolution hu hζ hIζ hB
  have hDeriv : deriv (spatialTestConvolution u θ t) = spatialTestConvolution u ψ t := by
    funext y
    exact (hasDerivAt_spatialTestConvolution (hu.comp (continuous_const.prodMk continuous_id))
      (hB t) hθ.continuous hψ (fun y => (hθ.differentiable (by decide) y).hasDerivAt)
      hs hs.deriv y).deriv
  have hDeriv₂ : deriv (spatialTestConvolution u ψ t) x = spatialTestConvolution u ζ t x := by
    have hψd : Differentiable ℝ ψ := (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hθ).2.2).1
    exact (hasDerivAt_spatialTestConvolution (hu.comp (continuous_const.prodMk continuous_id))
      (hB t) hψ hζ (fun y => (hψd y).hasDerivAt) hs.deriv hs.deriv.deriv x).deriv
  have hRealCenter (r : ℚ) (hr : (r : ℝ) ∈ Ioo a b) :
      spatialTestConvolution u θ r x =
        spatialTestConvolution u θ a x + (1 / 2 : ℝ) *
          ∫ s in a..(r : ℝ), spatialTestConvolution u ζ s x := by
    apply eqOn_openInterval_of_rat
      (hcv.comp ((continuous_const (y := (r : ℝ))).prodMk continuous_id))
      ((hcv.comp ((continuous_const (y := a)).prodMk continuous_id)).add
        ((continuous_const (y := (1 / 2 : ℝ))).mul
          (continuous_intervalIntegral_spatialTestConvolution hu hζ hIζ hB hr.1.le)))
      (fun y hy => hWeak r y hr hy) hx
  have hRate : Continuous (fun r => spatialTestConvolution u ζ r x) :=
    hcζ.comp (continuous_id.prodMk continuous_const)
  have hPrimitive : Continuous (fun r => ∫ s in a..r, spatialTestConvolution u ζ s x) :=
    intervalIntegral.continuous_primitive (μ := volume) (fun l r => hRate.intervalIntegrable l r) a
  have hReal := eqOn_openInterval_of_rat (hcv.comp (continuous_id.prodMk continuous_const))
    (continuous_const.add ((continuous_const (y := (1 / 2 : ℝ))).mul hPrimitive)) hRealCenter
  have hPrim := intervalIntegral.integral_hasDerivAt_right (hRate.intervalIntegrable a t)
    hRate.aestronglyMeasurable.stronglyMeasurableAtFilter hRate.continuousAt
  have hd := (hPrim.const_mul (1 / 2 : ℝ)).const_add (spatialTestConvolution u θ a x)
  rw [hDeriv, hDeriv₂]
  have hNear : ∀ᶠ r in 𝓝 t, r ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  have he := hd.congr_of_eventuallyEq (hNear.mono fun _ hr => hReal hr)
  convert he using 1
  ring

end SBM
