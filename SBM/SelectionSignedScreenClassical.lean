import SBM.SelectionScreenFreeRestart
import SBM.SelectionSignedScreenSpatial
import SBM.AbsorptionTestTimeRegularity

open MeasureTheory Set

namespace SBM.SelectionSignedScreenClassical

open SBM SBM.SelectionPhysicalScreenPerturbation SBM.SelectionSignedScreenKernelRestart
open SBM.SelectionSignedScreenSpatial SBM.SelectionScreenFreeRestart SBM.SelectionScreenedVariance

private theorem slab_slice_continuous {w : ℝ × ℝ → ℝ} {a T : ℝ}
    (hw : ContinuousOn w (Icc a T ×ˢ (univ : Set ℝ))) {r : ℝ} (hr : r ∈ Icc a T) :
    Continuous (fun x => w (r,x)) :=
  hw.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hr,mem_univ _⟩)

/-- Moving a spatial derivative onto the initial data and the source
gives a restarted mild equation for that derivative. -/
theorem restarted_heat_spatial_derivative
    {w g g' : ℝ × ℝ → ℝ} {a r F N M D : ℝ} (har : a ≤ r)
    (hf : Continuous (fun x => w (a,x))) (hf' : Measurable (fun x => absorptionSpaceDeriv w (a,x)))
    (hDf : ∀ y, HasDerivAt (fun x => w (a,x)) (absorptionSpaceDeriv w (a,y)) y)
    (hF : ∀ y, |w (a,y)| ≤ F) (hD : ∀ y, |absorptionSpaceDeriv w (a,y)| ≤ D)
    (hg : Measurable g) (hg' : Measurable g')
    (hM : ∀ u ∈ Ioo a r, ∀ y, |g (u,y)| ≤ M)
    (hN : ∀ u ∈ Ioo a r, ∀ y, |g' (u,y)| ≤ N)
    (hDg : ∀ u ∈ Ioo a r, ∀ y, HasDerivAt (fun z => g (u,z)) (g' (u,y)) y)
    (hmild : ∀ y, w (r,y) = heatFlow (fun z => w (a,z)) (r-a) y + heatDuhamel g a r y)
    (x : ℝ) :
    absorptionSpaceDeriv w (r,x) =
      heatFlow (fun z => absorptionSpaceDeriv w (a,z)) (r-a) x + heatDuhamel g' a r x := by
  have h := (hasDerivAt_heatFlow_move_to_data hf hf' hDf hF hD (r-a) x).add
    (hasDerivAt_heatDuhamel hg har hM x)
  have hd : HasDerivAt (fun y => w (r,y))
      (heatFlow (fun z => absorptionSpaceDeriv w (a,z)) (r-a) x +
        heatDuhamelSpatialDerivative g a r x) x := (funext hmild).symm ▸ h
  calc
    _ = _ := hd.deriv
    _ = _ := by rw [heatDuhamelSpatialDerivative_eq_of_data hg hg' hM hN hDg]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]

private theorem signed_screen_abs_le_positive_slab
    {q c a ζ tilt A b : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 ≤ tilt) (hA : 0 ≤ A)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hb : 0 < b) {r : ℝ} (hr : b ≤ r) (x : ℝ) :
    |(V-H) (r,x)| ≤ (q*kernelConstant+A*tilt*(Real.sqrt a)⁻¹)*(Real.sqrt b)⁻¹ := by
  have hB : 0 ≤ q*kernelConstant+A*tilt*(Real.sqrt a)⁻¹ := by unfold kernelConstant; positivity
  exact (signed_screen_potential_cap hq ha hζ htilt hA hV hH (hb.trans_le hr) x).trans
    (mul_le_mul_of_nonneg_left ((inv_le_inv₀ (Real.sqrt_pos.mpr (hb.trans_le hr))
      (Real.sqrt_pos.mpr hb)).mpr (Real.sqrt_le_sqrt hr)) hB)

private theorem signed_screen_first_spatial (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) {b T : ℝ} (hb : 0 < b) (hbT : b ≤ T) :
    let U := V-H
    ContinuousOn U (Icc b T ×ˢ (univ : Set ℝ)) ∧
      ContinuousOn (absorptionSpaceDeriv U) (Icc b T ×ˢ (univ : Set ℝ)) ∧
      ∃ M ≥ 0, ∀ r ∈ Icc b T, ∀ x,
        HasDerivAt (fun z => U (r,z)) (absorptionSpaceDeriv U (r,x)) x ∧
        |absorptionSpaceDeriv U (r,x)| ≤ M := by
  let U := V-H
  let c₀ := b/2
  have hc : 0 < c₀ := by dsimp [c₀]; positivity
  have hcb : c₀ < b := by dsimp [c₀]; linarith
  let F := (q*kernelConstant+A*tilt*(Real.sqrt a)⁻¹)*(Real.sqrt c₀)⁻¹
  have hU : Measurable U := hV.1.sub hH.measurable
  have hF (r : ℝ) (hr : c₀ ≤ r) (z : ℝ) : |U (r,z)| ≤ F :=
    signed_screen_abs_le_positive_slab hq ha hζ htilt.le hA hV hH hc hr z
  refine bounded_restarted_heat_first_spatial hcb hbT ((hU.pow_const 2).const_mul (-(1/2:ℝ)))
    (hU.comp (measurable_const.prodMk measurable_id)) (hF c₀ le_rfl) (N := F^2/2) ?_ ?_
  · intro r hr y
    rw [abs_mul,abs_neg,abs_div,abs_one,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hF r hr.1 y) 2)
      (by norm_num : 0 ≤ (1:ℝ)/2)).trans_eq (by ring)
  · intro r hr y
    have h := physical_signed_screen_absorption_restart W hq ha hζ htilt hA hV hH hG hc
      (hcb.trans_le hr.1) y
    dsimp only at h
    rw [quadraticAbsorptionMap] at h
    rw [heatDuhamel_const_mul]
    exact h.trans (by dsimp [U]; ring)

/-- The actual signed log-Laplace profile is spatially C² on every
positive closed slab. Restarting twice moves a derivative from the heat
kernel to the known polynomial source. -/
theorem signed_screen_spatialC2 (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) {b T : ℝ} (hb : 0 < b) (hbT : b ≤ T) :
    AbsorptionTestSpatialC2 (V-H) b T := by
  let U := V-H
  let d := absorptionSpaceDeriv U
  let c₀ := b/2
  have hc : 0 < c₀ := by dsimp [c₀]; positivity
  have hcb : c₀ < b := by dsimp [c₀]; linarith
  have hcT : c₀ ≤ T := hcb.le.trans hbT
  let S := Icc c₀ T ×ˢ (univ : Set ℝ)
  obtain ⟨hU,hD,D,hD₀,hD1⟩ := signed_screen_first_spatial W hq ha hζ htilt hA hV hH hG hc hcT
  have hU₀ : Measurable U := hV.1.sub hH.measurable
  let F := (q*kernelConstant+A*tilt*(Real.sqrt a)⁻¹)*(Real.sqrt c₀)⁻¹
  have hF₀ : 0 ≤ F := by unfold F kernelConstant; positivity
  have hF (r : ℝ) (hr : c₀ ≤ r) (z : ℝ) : |U (r,z)| ≤ F :=
    signed_screen_abs_le_positive_slab hq ha hζ htilt.le hA hV hH hc hr z
  let g (p : ℝ × ℝ) := -(1/2:ℝ)*U p^2
  let g' := S.piecewise (fun p => -(U p*d p)) (fun _ => 0)
  have hg : Measurable g := (hU₀.pow_const 2).const_mul _
  have hg' : Measurable g' := (hU.mul hD).neg.measurable_piecewise
    continuous_zero.continuousOn (measurableSet_Icc.prod MeasurableSet.univ)
  have hEq (r : ℝ) (hr : r ∈ Icc c₀ T) (y : ℝ) : g' (r,y) = -(U (r,y)*d (r,y)) :=
    piecewise_eq_of_mem S _ _ ⟨hr,mem_univ _⟩
  have hb₁ (r : ℝ) (hr : r ∈ Icc c₀ T) (y : ℝ) : |g (r,y)| ≤ F^2/2 := by
    simp only [g,abs_mul,abs_neg,abs_div,abs_one,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_pow]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hF r hr.1 y) 2
    linarith only [hh]
  have hb₂ (r : ℝ) (hr : r ∈ Icc c₀ T) (y : ℝ) : |g' (r,y)| ≤ F*D := by
    rw [hEq r hr y,abs_neg,abs_mul]
    exact mul_le_mul (hF r hr.1 y) (hD1 r hr y).2 (abs_nonneg _) hF₀
  have hdg (r : ℝ) (hr : r ∈ Icc c₀ T) (y : ℝ) :
      HasDerivAt (fun x => g (r,x)) (g' (r,y)) y := by
    rw [hEq r hr y]
    convert ((hD1 r hr y).1.pow 2).const_mul (-(1/2:ℝ)) using 1
    ring
  have hInit : Continuous (fun y => U (c₀,y)) := slab_slice_continuous hU ⟨le_rfl,hcT⟩
  have hInit' : Continuous (fun y => d (c₀,y)) := slab_slice_continuous hD ⟨le_rfl,hcT⟩
  have hdMild (r : ℝ) (hr : r ∈ Icc b T) (y : ℝ) :
      d (r,y) = heatFlow (fun z => d (c₀,z)) (r-c₀) y + heatDuhamel g' c₀ r y := by
    refine restarted_heat_spatial_derivative (hcb.le.trans hr.1) hInit hInit'.measurable
      (fun x => (hD1 c₀ ⟨le_rfl,hcT⟩ x).1) (hF c₀ le_rfl)
      (fun x => (hD1 c₀ ⟨le_rfl,hcT⟩ x).2) hg hg'
      (fun r' hr' => hb₁ r' ⟨hr'.1.le,hr'.2.le.trans hr.2⟩)
      (fun r' hr' => hb₂ r' ⟨hr'.1.le,hr'.2.le.trans hr.2⟩)
      (fun r' hr' => hdg r' ⟨hr'.1.le,hr'.2.le.trans hr.2⟩) ?_ y
    intro z
    have h := physical_signed_screen_absorption_restart W hq ha hζ htilt hA hV hH hG hc
      (hcb.trans_le hr.1) z
    dsimp only at h
    rw [quadraticAbsorptionMap] at h
    rw [show g = (fun p => -(1/2:ℝ)*U p^2) from rfl, heatDuhamel_const_mul]
    exact h.trans (by dsimp [U]; ring)
  obtain ⟨_,hc₂,E,hE,hE'⟩ := bounded_restarted_heat_first_spatial hcb hbT hg'
    hInit'.measurable (fun y => (hD1 c₀ ⟨le_rfl,hcT⟩ y).2) hb₂ hdMild
  have hsub : Icc b T ×ˢ (univ : Set ℝ) ⊆ S := fun _ h => ⟨⟨hcb.le.trans h.1.1,h.1.2⟩,h.2⟩
  refine ⟨hU.mono hsub,hD.mono hsub,hc₂,?_,⟨D,hD₀,fun p hp => (hD1 p.1 (hsub hp).1 p.2).2⟩,
    ⟨E,hE,fun p hp => (hE' p.1 hp.1 p.2).2⟩⟩
  intro r hr
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨fun y => (hD1 r ⟨hcb.le.trans hr.1,hr.2⟩ y).1.differentiableAt, by norm_num,?_⟩
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun y => (hE' r hr y).1.differentiableAt,?_⟩
  exact slab_slice_continuous hc₂ hr


/-- The signed profile has the classical absorption generator on the
closed positive slab. The regularity theorem is applied to its own
signed restart data. -/
theorem signed_screen_classical_time (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) {b T : ℝ} (hb : 0 < b) (hbT : b ≤ T) :
    let U := V-H
    AbsorptionTestSpatialC2 U b T ∧ ∀ s ∈ Icc b T, ∀ x,
      HasDerivWithinAt (fun r => U (r,x)) (absorptionTestGenerator U (s,x)) (Icc b T) s := by
  let U := V-H
  have hC := signed_screen_spatialC2 W hq ha hζ htilt hA hV hH hG hb hbT
  have hM (r : ℝ) (hr : b ≤ r) (z : ℝ) :=
    signed_screen_abs_le_positive_slab hq ha hζ htilt.le hA hV hH hb hr z
  refine ⟨hC, (quadraticAbsorption_classical_time_closed
    (slab_slice_continuous hC.value_continuous ⟨le_rfl,hbT⟩) hbT (hM b le_rfl)
    (hV.1.sub hH.measurable) (fun r hr => hM r hr.1) ?_ hC).2⟩
  intro r hr x
  rcases hr.1.eq_or_lt with he | h
  · subst r
    simp [quadraticAbsorptionMap,heatFlow,heatDuhamel]
  · exact physical_signed_screen_absorption_restart W hq ha hζ htilt hA hV hH hG hb h x


/-- The actual strength-test kernel is spatially C² on every positive
closed slab. Its differentiated source is the product rule applied to
the signed killing profile and the kernel. -/
theorem signed_screen_derivative_spatialC2 (W : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) {b T : ℝ} (hb : 0 < b) (hbT : b ≤ T) :
    AbsorptionTestSpatialC2 (fun p => SelectionFiniteKernelComparison.kernelOn (V-H) 0 p.1 c p.2) b T := by
  let U := V-H
  let w (p : ℝ × ℝ) := SelectionFiniteKernelComparison.kernelOn U 0 p.1 c p.2
  let a₀ := b/2
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  have hab : a₀ < b := by dsimp [a₀]; linarith
  have haT : a₀ ≤ T := hab.le.trans hbT
  let S := Icc a₀ T ×ˢ (univ : Set ℝ)
  let B := q*kernelConstant+A*tilt*(Real.sqrt a)⁻¹
  have hB : 0 ≤ B := by unfold B kernelConstant; positivity
  have hUm : Measurable U := hV.1.sub hH.measurable
  have hCap (r : ℝ) (hr : 0 < r) (y : ℝ) : |U (r,y)| ≤ B*(Real.sqrt r)⁻¹ :=
    signed_screen_potential_cap hq ha hζ htilt.le hA hV hH hr y
  have hWm : Measurable w := SelectionFiniteKernelComparison.measurable_kernelOn W hUm hCap
    measurable_const measurable_fst measurable_const measurable_snd
  obtain ⟨hU,hUD,P,hP,hP'⟩ := signed_screen_first_spatial W hq ha hζ htilt hA hV hH hG ha₀ haT
  obtain ⟨hW,hWD,Q,hQ,hQ'⟩ := signed_kernel_first_spatial W hUm hB ha₀ haT hCap c
  let Fu := B*(Real.sqrt a₀)⁻¹
  let Fw := heatKernel a₀ 0*Real.exp (2*B*Real.sqrt T)
  have hFu : 0 ≤ Fu := by dsimp [Fu]; positivity
  have hFw : 0 ≤ Fw := mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le
  have hUcap (r : ℝ) (hr : a₀ ≤ r) (y : ℝ) : |U (r,y)| ≤ Fu :=
    signed_screen_abs_le_positive_slab hq ha hζ htilt.le hA hV hH ha₀ hr y
  have hWcap (r : ℝ) (hr : r ∈ Icc a₀ T) (y : ℝ) : |w (r,y)| ≤ Fw := by
    have hr₀ := ha₀.trans_le hr.1
    have h := signed_zero_kernel_heat_comparison W hUm hr₀ hCap c y
    have hp := (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le).trans h.1
    change |SelectionFiniteKernelComparison.kernelOn U 0 r c y| ≤ Fw
    rw [SelectionFiniteKernelComparison.kernelOn_eq le_rfl hr₀,abs_of_nonneg hp]
    exact h.2.trans (mul_le_mul ((heatKernel_le_at_zero hr₀ _).trans
      (heatKernel_zero_antitone ha₀ hr.1)) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.2) (by positivity)))
      (Real.exp_pos _).le (heatKernel_nonneg _ _))
  let d := absorptionSpaceDeriv w
  let g (p : ℝ × ℝ) := -(U p*w p)
  let g' := S.piecewise (fun p => -(absorptionSpaceDeriv U p*w p+U p*d p)) (fun _ => 0)
  have hg : Measurable g := (hUm.mul hWm).neg
  have hg' : Measurable g' :=
    ((hUD.mul hW).add (hU.mul hWD)).neg.measurable_piecewise continuous_zero.continuousOn
      (measurableSet_Icc.prod MeasurableSet.univ)
  have he (r : ℝ) (hr : r ∈ Icc a₀ T) (z : ℝ) :
      g' (r,z) = -(absorptionSpaceDeriv U (r,z)*w (r,z)+U (r,z)*d (r,z)) :=
    piecewise_eq_of_mem S _ _ ⟨hr,mem_univ _⟩
  have hgb (r : ℝ) (hr : r ∈ Icc a₀ T) (z : ℝ) : |g (r,z)| ≤ Fu*Fw := by
    change |-(U (r,z)*w (r,z))| ≤ _
    rw [abs_neg,abs_mul]
    exact mul_le_mul (hUcap r hr.1 z) (hWcap r hr z) (abs_nonneg _) hFu
  have hgb' (r : ℝ) (hr : r ∈ Icc a₀ T) (z : ℝ) : |g' (r,z)| ≤ P*Fw+Fu*Q := by
    rw [he r hr z,abs_neg]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hP' r hr z).2 (hWcap r hr z) (abs_nonneg _) hP)
        (mul_le_mul (hUcap r hr.1 z) (hQ' r hr z).2 (abs_nonneg _) hFu))
  have hdg (r : ℝ) (hr : r ∈ Icc a₀ T) (z : ℝ) :
      HasDerivAt (fun y => g (r,y)) (g' (r,z)) z := by
    rw [he r hr z]
    exact (((hP' r hr z).1.mul (hQ' r hr z).1).neg)
  have hi : Continuous (fun z => w (a₀,z)) := slab_slice_continuous hW ⟨le_rfl,haT⟩
  have hi' : Continuous (fun z => d (a₀,z)) := slab_slice_continuous hWD ⟨le_rfl,haT⟩
  have hm (r : ℝ) (hr : r ∈ Icc b T) (x : ℝ) :
      d (r,x) = heatFlow (fun z => d (a₀,z)) (r-a₀) x + heatDuhamel g' a₀ r x := by
    refine restarted_heat_spatial_derivative (hab.le.trans hr.1) hi hi'.measurable
      (fun y => (hQ' a₀ ⟨le_rfl,haT⟩ y).1) (hWcap a₀ ⟨le_rfl,haT⟩)
      (fun y => (hQ' a₀ ⟨le_rfl,haT⟩ y).2) hg hg'
      (fun v hv => hgb v ⟨hv.1.le,hv.2.le.trans hr.2⟩)
      (fun v hv => hgb' v ⟨hv.1.le,hv.2.le.trans hr.2⟩)
      (fun v hv => hdg v ⟨hv.1.le,hv.2.le.trans hr.2⟩) ?_ x
    exact signed_zero_kernel_restart W hUm hB ha₀ (hab.trans_le hr.1) hCap c
  obtain ⟨_,hC,E,hE,hE'⟩ := bounded_restarted_heat_first_spatial hab hbT hg'
    hi'.measurable (fun y => (hQ' a₀ ⟨le_rfl,haT⟩ y).2) hgb' hm
  have hsub : Icc b T ×ˢ (univ : Set ℝ) ⊆ S := fun _ h => ⟨⟨hab.le.trans h.1.1,h.1.2⟩,h.2⟩
  refine ⟨hW.mono hsub,hWD.mono hsub,hC,?_,⟨Q,hQ,fun p hp => (hQ' p.1 (hsub hp).1 p.2).2⟩,
    ⟨E,hE,fun p hp => (hE' p.1 hp.1 p.2).2⟩⟩
  intro r hr
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨fun y => (hQ' r ⟨hab.le.trans hr.1,hr.2⟩ y).1.differentiableAt, by norm_num,?_⟩
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun y => (hE' r hr y).1.differentiableAt,?_⟩
  exact slab_slice_continuous hC hr

end SBM.SelectionSignedScreenClassical
