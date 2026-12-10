import SBM.ScalarReplaySliceEnergy

open Filter Function MeasureTheory Set
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionFiniteSeparationTest

namespace SBM

noncomputable def separationTimeMeasure : Measure ℝ := volume.restrict (Ioc (1 : ℝ) 3)
noncomputable def separationSpaceMeasure : Measure ℝ := volume.restrict (Icc (-3 : ℝ) 3)
noncomputable def separationRectangleMeasure : Measure SpaceTime :=
  separationTimeMeasure.prod separationSpaceMeasure

instance : IsFiniteMeasure separationTimeMeasure := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioc (1 : ℝ) 3)))
instance : IsFiniteMeasure separationSpaceMeasure := inferInstanceAs (IsFiniteMeasure (volume.restrict (Icc (-3 : ℝ) 3)))
instance : IsFiniteMeasure separationRectangleMeasure := inferInstanceAs (IsFiniteMeasure
  (separationTimeMeasure.prod separationSpaceMeasure))

/-- Reorder the observed time as the outermost integration variable. -/
theorem measurePreserving_rectangle_slice {B : Type*} [MeasurableSpace B]
    (μ : Measure B) [SFinite μ] (ν τ : Measure ℝ) [SFinite ν] [SFinite τ] (n : ℕ) :
    MeasurePreserving (fun z : ((B × ℝ × ℝ) × Signs n) => (z.1.2.1,((z.2,z.1.1),z.1.2.2)))
      ((μ.prod (ν.prod τ)).prod (fairSigns n)) (ν.prod (((fairSigns n).prod μ).prod τ)) := by
  exact ((measurePreserving_prodAssoc ν ((fairSigns n).prod μ) τ).comp
    (((Measure.measurePreserving_swap (μ := (fairSigns n).prod μ) (ν := ν)).prod
      (MeasurePreserving.id τ)).comp (measurePreserving_prodAssoc ((fairSigns n).prod μ) ν τ).symm)).comp
    (measurePreserving_sign_spatial μ (ν.prod τ) n)

/-- Scalar sign orthogonality integrated over the full rectangle.
This formulation uses the actual measurable replay fields and needs
no choice of continuous versions for individual sign sections. -/
theorem scalar_finite_replay_separation
    {B : Type*} [MeasurableSpace B] {μ : Measure B} [IsFiniteMeasure μ] {n : ℕ}
    (U : Signs n → B → ℝ → ℝ → ℝ)
    (hU : ∀ e, Measurable (fun p : B × SpaceTime => U e p.1 p.2.1 p.2.2))
    (h₂ : ∀ e, MemLp (fun p : B × SpaceTime => U e p.1 p.2.1 p.2.2) 2
      (μ.prod separationRectangleMeasure))
    {I : Type*} [Fintype I] (active : I ↪ Fin n)
    {H m c freq : ℝ} (hH : 0 < H) (hc : 0 ≤ c)
    (clock : I → ℝ) (hClock : ∀ i, 1 ≤ clock i+H ∧ clock i+2*H ≤ 3)
    (p : I → ℝ) (hFreq : freq ≤ m*∑ i,p i) :
    let Q := (fairSigns n).prod μ
    let Δ (i : Fin n) (z : Signs n × B) (t x : ℝ) :=
      branchDifference n i.val (fun e => U e z.2 t x) z.1
    let energy (i : Fin n) (t : ℝ) :=
      ∫ z : (Signs n × B) × ℝ, (Δ i z.1 t z.2)^2 ∂Q.prod separationSpaceMeasure
    (∀ i, ∀ᵐ s ∂volume.restrict (Ioc H (2*H)), c*(m*p i) ≤ energy (active i) (clock i+s)) →
    (1/2)*H*c*freq ≤ ∫ z : (B × SpaceTime) × (Signs n × Signs n),
      (U z.2.1 z.1.1 z.1.2.1 z.1.2.2 - U z.2.2 z.1.1 z.1.2.1 z.1.2.2)^2
        ∂(μ.prod separationRectangleMeasure).prod ((fairSigns n).prod (fairSigns n)) := by
  intro Q Δ energy hResponse
  let ν := μ.prod separationRectangleMeasure
  let V (z : (B × SpaceTime) × Signs n) := U z.2 z.1.1 z.1.2.1 z.1.2.2
  have hNorm (i : Fin n) (e : Signs n) : MemLp
      (fun z : B × SpaceTime => branchDifference n i.val (fun s => V (z,s)) e) 2 ν := by
    simp only [V,← projection_forceSign_difference i,signProjection_eq_mean_fill,signMean]
    exact (memLp_finset_sum Finset.univ (fun s _ =>
      (h₂ (forceSign (fillSuffix i.val e s) i true)).sub
        (h₂ (forceSign (fillSuffix i.val e s) i false)))).const_smul ((2 : ℝ)^n)⁻¹
  have hMeas (i : Fin n) (e : Signs n) : StronglyMeasurable
      (fun z : B × SpaceTime => branchDifference n i.val (fun s => V (z,s)) e) := by
    simp only [V,← projection_forceSign_difference i,signProjection_eq_mean_fill,signMean]
    exact (Finset.stronglyMeasurable_fun_sum Finset.univ (fun s _ =>
      ((hU (forceSign (fillSuffix i.val e s) i true)).sub
        (hU (forceSign (fillSuffix i.val e s) i false))).stronglyMeasurable)).const_smul ((2 : ℝ)^n)⁻¹
  have hI (i : Fin n) : Integrable (fun z : (B × SpaceTime) × Signs n =>
      (branchDifference n i.val (fun s => V (z.1,s)) z.2)^2) (ν.prod (fairSigns n)) :=
    finite_right_integrable (fun e => (hMeas i e).pow 2) (fun e => (hNorm i e).integrable_sq)
  have hMP := measurePreserving_rectangle_slice μ separationTimeMeasure separationSpaceMeasure n
  let swap : ((B × SpaceTime) × Signs n) ≃ᵐ ℝ × ((Signs n × B) × ℝ) :=
    MeasurableEquiv.prodComm.trans (MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodAssoc.symm).trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc)))
  have hSwap : MeasurePreserving swap (ν.prod (fairSigns n)) (separationTimeMeasure.prod (Q.prod separationSpaceMeasure)) := hMP
  let g (i : Fin n) (z : ℝ × ((Signs n × B) × ℝ)) := (Δ i z.2.1 z.1 z.2.2)^2
  have hGi (i : Fin n) : Integrable (g i) (separationTimeMeasure.prod (Q.prod separationSpaceMeasure)) := by
    have h := hSwap.symm.integrable_comp_of_integrable (hI i)
    exact h
  have hEi (i : Fin n) : IntervalIntegrable (energy i) volume 1 3 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1:ℝ) ≤ 3)).2
    exact (hGi i).integral_prod_left
  have hEq (i : Fin n) : (∫ t in (1 : ℝ)..3, energy i t) =
      ∫ z : (B × SpaceTime) × Signs n, (branchDifference n i.val (fun s => V (z.1,s)) z.2)^2
        ∂ν.prod (fairSigns n) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 3)]
    change (∫ t, energy i t ∂separationTimeMeasure) = _
    rw [← integral_prod (g i) (hGi i)]
    exact (hSwap.integral_comp swap.measurableEmbedding (g i)).symm
  have hOne (i : I) : H*(c*(m*p i)) ≤ ∫ t in (1:ℝ)..3, energy (active i) t :=
    separation_time_window_le hH (hClock i).1 (hClock i).2 (hEi (active i))
      (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _) (hResponse i)
  have hSum := Finset.sum_le_sum fun (i : I) (_ : i ∈ Finset.univ) => hOne i
  simp_rw [← mul_assoc] at hSum
  rw [← Finset.mul_sum] at hSum
  have hD := integrated_independent_sign_distance_eq_sum (V := V) (μ := ν)
    (fun e => (hU e).stronglyMeasurable) h₂
  simp only [Real.norm_eq_abs,sq_abs,← hEq] at hD
  change _ ≤ ∫ z : (B × SpaceTime) × (Signs n × Signs n),
    (V (z.1,z.2.1)-V (z.1,z.2.2))^2 ∂ν.prod ((fairSigns n).prod (fairSigns n))
  rw [hD]
  have hActive : (∑ i : I, ∫ t in (1:ℝ)..3, energy (active i) t) ≤
      ∑ i : Fin n, ∫ t in (1:ℝ)..3, energy i t := by
    classical
    have hMap : (∑ i ∈ Finset.univ.map active, (∫ t in (1:ℝ)..3, energy i t)) =
        ∑ i : I, ∫ t in (1:ℝ)..3, energy (active i) t :=
      Finset.sum_map Finset.univ active _
    rw [← hMap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
      intervalIntegral.integral_nonneg (by norm_num) (fun _ _ =>
        integral_nonneg fun _ => sq_nonneg _))
  have hs : H*c*(m*∑ i,p i) ≤ ∑ i : I, ∫ t in (1:ℝ)..3, energy (active i) t := by
    simpa only [mul_assoc] using hSum
  have hb := (mul_le_mul_of_nonneg_left hFreq (mul_nonneg hH.le hc)).trans (hs.trans hActive)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1/2)

end SBM
