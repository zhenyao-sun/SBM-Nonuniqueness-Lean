import SBM.SelectionSignedScreenClassical

open MeasureTheory Set Filter
open scoped Topology Interval

namespace SBM.SelectionSignedScreenDerivativeTime

open SBM SBM.SelectionSignedScreenKernelRestart SBM.SelectionSignedScreenClassical
open SBM.SelectionPhysicalScreenPerturbation SBM.SelectionFiniteKernelComparison SBM.SelectionScreenedVariance

private theorem restarted_heat_hasRightDeriv {w g : ℝ × ℝ → ℝ} {b T F M : ℝ}
    (hC : AbsorptionTestSpatialC2 w b T)
    (hg : Measurable g) (hgc : ContinuousOn g (Icc b T ×ˢ (univ : Set ℝ)))
    (hF : ∀ r ∈ Icc b T, ∀ y, |w (r,y)| ≤ F)
    (hM : ∀ r ∈ Icc b T, ∀ y, |g (r,y)| ≤ M)
    {r : ℝ} (hr : r ∈ Ico b T)
    (hMild : ∀ s ∈ Ioc r T, ∀ x, w (s,x) =
      heatFlow (fun y => w (r,y)) (s-r) x + heatDuhamel g r s x) (x : ℝ) :
    HasDerivWithinAt (fun s => w (s,x))
      (absorptionSpaceDeriv (absorptionSpaceDeriv w) (r,x)/2+g (r,x)) (Ici r) r := by
  have hr' : r ∈ Icc b T := ⟨hr.1,hr.2.le⟩
  obtain ⟨D,_,hD⟩ := hC.first_bound
  obtain ⟨E,_,hE⟩ := hC.second_bound
  have hHeat := tendsto_heatFlow_initialDerivative (hC.slices r hr') (hF r hr')
    (fun y => hD (r,y) ⟨hr',mem_univ _⟩) (fun y => hE (r,y) ⟨hr',mem_univ _⟩) x
  have hSrc := tendsto_heatDuhamel_average_at_restart hg hr.2 x
    ((hgc (r,x) ⟨hr',mem_univ _⟩).mono fun p hp => ⟨⟨hr.1.trans hp.1.1,hp.1.2⟩,hp.2⟩)
    (M := M) (fun s hs y => hM s ⟨hr.1.trans hs.1,hs.2⟩ y)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < T-r :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (sub_pos.mpr hr.2)).filter_mono nhdsWithin_le_nhds)
  have hd : Tendsto (fun t : ℝ => (w (r+t,x)-w (r,x))/t) (𝓝[>] 0)
      (𝓝 (absorptionSpaceDeriv (absorptionSpaceDeriv w) (r,x)/2+g (r,x))) := by
    refine (hHeat.add hSrc).congr' (hsmall.mono fun t ht => ?_)
    dsimp
    rw [hMild (r+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ x,
      show r+t-r=t by ring]
    ring
  apply HasDerivWithinAt.Ici_of_Ioi
  apply (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi_self : r ∉ Ioi r)).mpr
  have hsub : Tendsto (fun s : ℝ => s-r) (𝓝[>] r) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun s : ℝ => s-r) := by fun_prop
      simpa only [sub_self] using (hcont.tendsto r).mono_left (nhdsWithin_le_nhds (s := Ioi r))
    · exact (show ∀ᶠ s : ℝ in 𝓝[>] r, r < s from self_mem_nhdsWithin).mono
        fun s hs => sub_pos.mpr hs
  exact (hd.comp hsub).congr' (Eventually.of_forall fun s => by simp [slope_def_field])

/-- The closed-slab generator for a restarted heat equation with a
continuous signed source. The proof uses the existing heat and
Duhamel right-derivative limits. -/
theorem restarted_heat_classical_time {w g : ℝ × ℝ → ℝ} {b T F M : ℝ} (hbT : b ≤ T)
    (hC : AbsorptionTestSpatialC2 w b T)
    (hg : Measurable g) (hgc : ContinuousOn g (Icc b T ×ˢ (univ : Set ℝ)))
    (hF : ∀ r ∈ Icc b T, ∀ y, |w (r,y)| ≤ F)
    (hM : ∀ r ∈ Icc b T, ∀ y, |g (r,y)| ≤ M)
    (hMild : ∀ r ∈ Icc b T, ∀ s ∈ Ioc r T, ∀ x,
      w (s,x) = heatFlow (fun y => w (r,y)) (s-r) x + heatDuhamel g r s x) :
    ∀ s ∈ Icc b T, ∀ x, HasDerivWithinAt (fun r => w (r,x))
      (absorptionSpaceDeriv (absorptionSpaceDeriv w) (s,x)/2+g (s,x)) (Icc b T) s := by
  let J (p : ℝ × ℝ) := absorptionSpaceDeriv (absorptionSpaceDeriv w) p/2+g p
  have hJ : ContinuousOn J (Icc b T ×ˢ (univ : Set ℝ)) :=
    (hC.second_continuous.div_const 2).add hgc
  intro s hs x
  have hcut (r : ℝ) : max b (min T r) ∈ Icc b T :=
    ⟨le_max_left _ _,max_le hbT (min_le_left _ _)⟩
  have hclamp (r : ℝ) (hr : r ∈ Icc b T) : max b (min T r) = r := by
    rw [min_eq_right hr.2,max_eq_right hr.1]
  have hext : Continuous (fun r => J (max b (min T r),x)) :=
    hJ.comp_continuous (show Continuous (fun r : ℝ => (max b (min T r),x)) by fun_prop)
      (fun r => ⟨hcut r,mem_univ _⟩)
  let p (s : ℝ) := w (b,x)+∫ v in b..s, J (max b (min T v),x)
  have hFTC (r : ℝ) : HasDerivAt p (J (max b (min T r),x)) r :=
    (intervalIntegral.integral_hasDerivAt_right (hext.intervalIntegrable _ _)
      hext.aestronglyMeasurable.stronglyMeasurableAtFilter hext.continuousAt).const_add _
  have heq : EqOn (fun s => w (s,x)) p (Icc b T) := by
    apply eq_of_has_deriv_right_eq (f' := fun s => J (s,x))
    · intro r hr
      exact restarted_heat_hasRightDeriv hC hg hgc hF hM hr (hMild r ⟨hr.1,hr.2.le⟩) x
    · intro r hr
      have hd := (hFTC r).hasDerivWithinAt (s := Ici r)
      rw [hclamp r ⟨hr.1,hr.2.le⟩] at hd
      exact hd
    · exact hC.value_continuous.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hr => ⟨hr,mem_univ _⟩)
    · exact (continuous_iff_continuousAt.mpr fun r => (hFTC r).continuousAt).continuousOn
    · simp [p]
  have hd := (hFTC s).hasDerivWithinAt (s := Icc b T)
  rw [hclamp s hs] at hd
  exact hd.congr heq (heq hs)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

/-- The actual signed derivative kernel satisfies its classical
backward-test generator on every closed positive-time slab after
reversing time. This theorem gives the forward form of that equation. -/
theorem signed_screen_derivative_classical_time (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) {b T : ℝ} (hb : 0 < b) (hbT : b ≤ T) :
    let U := V-H
    let D (p : ℝ × ℝ) := kernelOn U 0 p.1 c p.2
    AbsorptionTestSpatialC2 D b T ∧
    ∀ s ∈ Icc b T, ∀ x, HasDerivWithinAt (fun r => D (r,x))
      (absorptionSpaceDeriv (absorptionSpaceDeriv D) (s,x)/2 - U (s,x)*D (s,x)) (Icc b T) s := by
  let U := V-H
  let D (p : ℝ × ℝ) := kernelOn U 0 p.1 c p.2
  let B := q*kernelConstant+A*tilt*(Real.sqrt a)⁻¹
  have hB : 0 ≤ B := by unfold B kernelConstant; positivity
  let F := heatKernel b 0*Real.exp (2*B*Real.sqrt T)
  have hCap (r : ℝ) (hr : 0 < r) (z : ℝ) : |U (r,z)| ≤ B*(Real.sqrt r)⁻¹ :=
    signed_screen_potential_cap hq ha hζ htilt.le hA hV hH hr z
  have hUm : Measurable U := hV.1.sub hH.measurable
  have hDm : Measurable D := measurable_kernelOn W hUm hCap
    measurable_const measurable_fst measurable_const measurable_snd
  have hD := signed_screen_derivative_spatialC2 W hq ha hζ htilt hA hV hH hG hb hbT
  have hU := signed_screen_spatialC2 W hq ha hζ htilt hA hV hH hG hb hbT
  have hF (r : ℝ) (hr : r ∈ Icc b T) (z : ℝ) : |D (r,z)| ≤ F := by
    have hr₀ := hb.trans_le hr.1
    have h := signed_zero_kernel_heat_comparison W hUm hr₀ hCap c z
    have hp := (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le).trans h.1
    change |kernelOn U 0 r c z| ≤ F
    rw [kernelOn_eq le_rfl hr₀,abs_of_nonneg hp]
    exact h.2.trans (mul_le_mul ((heatKernel_le_at_zero hr₀ _).trans
      (heatKernel_zero_antitone hb hr.1)) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.2) (by positivity)))
      (Real.exp_pos _).le (heatKernel_nonneg _ _))
  have hM (r : ℝ) (hr : r ∈ Icc b T) (z : ℝ) : |-(U (r,z)*D (r,z))| ≤ (B*(Real.sqrt b)⁻¹)*F := by
    rw [abs_neg,abs_mul]
    have h := (hCap r (hb.trans_le hr.1) z).trans
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (Real.sqrt_pos.mpr (hb.trans_le hr.1))
        (Real.sqrt_pos.mpr hb)).mpr (Real.sqrt_le_sqrt hr.1)) hB)
    exact mul_le_mul h (hF r hr z) (abs_nonneg _) (by positivity)
  refine ⟨hD,?_⟩
  intro s hs x
  have h := restarted_heat_classical_time hbT hD ((hUm.mul hDm).neg)
    ((hU.value_continuous.mul hD.value_continuous).neg) hF hM
    (fun r hr t ht y => signed_zero_kernel_restart W hUm hB (hb.trans_le hr.1) ht.1 hCap c y) s hs x
  exact h

end SBM.SelectionSignedScreenDerivativeTime
