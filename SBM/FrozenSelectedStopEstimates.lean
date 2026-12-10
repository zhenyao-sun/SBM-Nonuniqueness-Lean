import SBM.FrozenSelectedGrowthStop
import SBM.RegularizedFrozenSelectedCutoff
import SBM.CenteredMovingInteriorTest

open Filter Function MeasureTheory ProbabilityTheory Set
open SBM.SelectionInteriorCutoff

namespace SBM.FrozenSelectedGrowthStop

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {a T m κ c low high : ℝ} {j Z : Field Ω}

noncomputable def tilted (S : FrozenSelectedGrowthStop W a T m κ c low high j Z) : Measure Ω :=
  (likelihoodMeasure P (S.A T))[|S.event]

theorem tilted_event_nonzero (S : FrozenSelectedGrowthStop W a T m κ c low high j Z) :
    likelihoodMeasure P (S.A T) S.event ≠ 0 := by
  rw [S.density_event]
  exact S.event_nonzero

theorem tilted_absolutelyContinuous (S : FrozenSelectedGrowthStop W a T m κ c low high j Z) :
    S.tilted ≪ P :=
  cond_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

theorem inverse_on_event (S : FrozenSelectedGrowthStop W a T m κ c low high j Z)
    {ω : Ω} (hω : ω ∈ S.event) : S.d ω = (S.M a ω)⁻¹ := by
  rw [S.reciprocal, indicator_of_mem hω]

theorem inverse_pos (S : FrozenSelectedGrowthStop W a T m κ c low high j Z)
    (hm : 0 < m) (hlow : 0 < low) {ω : Ω} (hω : ω ∈ S.event) : 0 < S.d ω := by
  rw [S.inverse_on_event hω]
  exact inv_pos.mpr ((mul_pos hlow hm).trans_le (S.mass_start ω hω).1)

theorem inverse_ge (S : FrozenSelectedGrowthStop W a T m κ c low high j Z)
    (hm : 0 < m) (hlow : 0 < low) {ω : Ω} (hω : ω ∈ S.event) :
    1 ≤ high*m * S.d ω := by
  have hp := (mul_pos hlow hm).trans_le (S.mass_start ω hω).1
  rw [S.inverse_on_event hω]
  calc
    1 = S.M a ω * (S.M a ω)⁻¹ := (mul_inv_cancel₀ hp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (S.mass_start ω hω).2 (inv_nonneg.mpr hp.le)

theorem early_stop_real (S : FrozenSelectedGrowthStop W a T m κ c low high j Z) {t : ℝ} (ht : t < T) :
    S.tilted.real {ω | S.τ ω ≤ t} ≤ 1/10 := by
  have hMeasure := (measure_mono (show {ω | S.τ ω ≤ t} ⊆ {ω | S.τ ω < T}
    from fun _ h => h.trans_lt ht)).trans S.early_stop
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMeasure).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))

/-- A positive delay makes the survival gate rare in the original
conditional law, with its exact linear mesh bound. -/
theorem survival_probability_le (S : FrozenSelectedGrowthStop W a T m κ c low high j Z)
    {t H : ℝ} (ht : t ∈ Icc a T) (hH : 0 < H) (hDelay : H ≤ t-a)
    (hm : 0 < m) (hlow : 0 < low) (hhigh : 0 ≤ high) (hc : 0 < c) (hq : 0 ≤ 1+κ) :
    (P[|S.event]).real {ω | t < S.τ ω} ≤ (high/(c*H^(1+κ)))*m := by
  have hSurv : MeasurableSet {ω | t < S.τ ω} :=
    S.stopping.measurableSpace_le _ (S.stopping.measurableSet_gt' t)
  have hOn : ∀ᵐ ω ∂P[|S.event], ω ∈ S.event :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (F.filtration.le a _ S.event_measurable))
  have hFloor : ∀ᵐ ω ∂P[|S.event], t < S.τ ω → c*H^(1+κ) ≤ (high*m)*S.A t ω := by
    filter_upwards [hOn] with ω he hτ
    have hP : H^(1+κ) ≤ (m+(t-a))^(1+κ) :=
      Real.rpow_le_rpow hH.le (by linarith) hq
    rw [S.density_eq t ht ω he]
    calc
      _ ≤ S.M t ω := (mul_le_mul_of_nonneg_left hP hc.le).trans (S.floor ω he t ⟨ht.1,hτ.le⟩)
      _ = 1 * S.M t ω := (one_mul _).symm
      _ ≤ (high*m*S.d ω)*S.M t ω := mul_le_mul_of_nonneg_right (S.inverse_ge hm hlow he)
        ((mul_pos hc (Real.rpow_pos_of_pos (hH.trans_le (by linarith)) _)).le.trans
          (S.floor ω he t ⟨ht.1,hτ.le⟩))
      _ = _ := by ring
  have h := selected_survival_reference_probability_le F.filtration S.martingale ht.1
    (S.nonnegative t) (ae_of_all _ S.initial_density) S.event_measurable S.event_nonzero hSurv
    (mul_nonneg hhigh hm.le) (mul_pos hc (Real.rpow_pos_of_pos hH _)) hFloor
  convert h using 1 <;> ring

end SBM.FrozenSelectedGrowthStop

namespace SBM

open SelectionInteriorCutoff

theorem moving_interior_cutoff_bounds (m θ v y : ℝ) :
    0 ≤ movingCutoff interiorCutoffProfile m θ v y ∧
      movingCutoff interiorCutoffProfile m θ v y ≤ 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  exact ⟨b.nonneg, b.le_one⟩

theorem moving_interior_cutoff_eq_one {m θ v y : ℝ} (h : 0 < m+v)
    (hy : |y| < (m+v)^θ) : movingCutoff interiorCutoffProfile m θ v y = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  change b (y / (m+v)^θ) = 1
  apply b.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos (Real.rpow_pos_of_pos h θ)]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos h θ)).2 (by simpa [b] using hy.le)

namespace FrozenSelectedGrowthStop

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The archived positive frozen signal under the original
conditional law, from the actual frozen gap density. -/
theorem frozen_cutoff_lower
    {η a T m θ κ c low high t b L center : ℝ}
    (hη : 0 ≤ η) (ha : 0 < a) (hat : a < t) (htT : t < T)
    (hm : 0 < m) (hLow : 0 < low) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    {R₀ : ℝ}
    (hU : ∀ ω r x, 0 < r → (r,x) ∉ Ioc 0 a ×ˢ Icc (-R₀) R₀ → U.control ω r x = 0)
    (hV : ∀ ω r x, 0 < r → (r,x) ∉ Ioc 0 a ×ˢ Icc (-R₀) R₀ → V.control ω r x = 0)
    (hPosU : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ U.field ω r x)
    (hPosV : ∀ ω r x, r ∈ Ioc 0 T → 0 ≤ V.field ω r x)
    (hOrd : ∀ r ∈ Icc a T, ∀ ω x, V.field ω r x ≤ U.field ω r x)
    {j : Field Ω}
    (S : FrozenSelectedGrowthStop W a T m κ c low high j (fun ω r x => U.field ω r x - V.field ω r x)) :
    let Z (r : ℝ) (ω : Ω) (x : ℝ) := U.field ω r x - V.field ω r x
    let ρ := normalizedGapMeasure (Z a) S.event
    let h := m+(t-a)
    let r := h^θ
    (∀ᵐ ω ∂S.tilted, Integrable (fun x => Real.exp (b*(x-center)^2/m)) (ρ ω) ∧
      (∫ x, Real.exp (b*(x-center)^2/m) ∂ρ ω) ≤ L) →
    (low*m) * (1-1/10-(L+Real.sqrt 2)*Real.exp (-(min (b/4) (1/16)*r^2)/h)) ≤
      ∫ ω in {ω | t < S.τ ω}, (∫ x, movingCutoff interiorCutoffProfile m θ (t-a) (x-center) *
        Z t ω x) ∂P[|S.event] := by
  intro Z ρ h r hInit
  let φ (x : ℝ) := movingCutoff interiorCutoffProfile m θ (t-a) (x-center)
  have hh : 0 < h := add_pos hm (sub_pos.mpr hat)
  have hMeas : Measurable φ := by
    change Measurable (fun x : ℝ => interiorCutoffProfile ((x-center)/r))
    let test : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
    exact test.continuous.measurable.comp ((measurable_id.sub_const center).div_const r)
  have hBounds (x : ℝ) : 0 ≤ φ x ∧ φ x ≤ 1 := moving_interior_cutoff_bounds _ _ _ _
  have hEq (v : ℝ) (hv : v ∈ Icc a t) :
      ∀ᵐ ω ∂P, ω ∈ S.event → S.A v ω = S.d ω * ∫ x, Z v ω x := by
    have hv' : v ∈ Icc a T := ⟨hv.1,hv.2.trans htT.le⟩
    filter_upwards [S.mass_version v hv'] with ω hω hs
    rw [S.density_eq v hv' ω hs, hω]
  have hdUpper (ω : Ω) (hω : ω ∈ S.event) : S.d ω ≤ (low*m)⁻¹ :=
    (le_abs_self _).trans (S.reciprocal_bound ω)
  exact U.frozen_selected_cutoff_reference_lower hη hf hfI hBf V ha ha le_rfl hat htT.le hU hV
    (fun v hv ω x => hPosU ω v x ⟨ha.trans_le hv.1,hv.2.trans htT.le⟩)
    (fun v hv ω x => hPosV ω v x ⟨ha.trans_le hv.1,hv.2.trans htT.le⟩)
    (fun v hv => ae_of_all _ (hOrd v ⟨hv.1,hv.2.trans htT.le⟩))
    S.martingale S.nonnegative S.mean_one S.event_measurable
    (inv_nonneg.mpr (mul_pos hLow hm).le) S.reciprocal_measurable S.reciprocal_bound
    (fun ω hω => S.inverse_pos hm hLow hω) hEq
    S.tilted_event_nonzero S.event_nonzero (ae_of_all _ S.initial_density) S.stopping
    hMeas (fun x => (hBounds x).1) (fun x => (hBounds x).2) hb hm (by dsimp [h]; linarith)
    (by dsimp [h]; linarith) (Real.rpow_pos_of_pos hh _) (fun x hx => moving_interior_cutoff_eq_one hh hx)
    (mul_pos hLow hm) hdUpper hInit (S.early_stop_real htT)

end FrozenSelectedGrowthStop
end SBM
