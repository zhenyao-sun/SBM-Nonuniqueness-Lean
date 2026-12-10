import SBM.PhysicalBridgePathOrderedMoments
import SBM.SelectionFinitePointStrength
import SBM.SelectionStrengthDerivative

open MeasureTheory Set Filter
open scoped Topology BigOperators NNReal

namespace SBM.SelectionFiniteKernelComparison

open SBM SBM.SelectionFinitePointMild SBM.SelectionFinitePointStrength
open SBM.SelectionStrengthDerivative SBM.SelectionScreenedVariance

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem bridge_path_integrable (W : PhysicalBridgeDrivingLaw μ)
    {V : ℝ × ℝ → ℝ} (hm : Measurable V) {b : ℝ → ℝ} {a t : ℝ}
    (hbi : IntegrableOn b (Ioo a t)) (hb : ∀ r ∈ Ioo a t, ∀ x, |V (r,x)| ≤ b r)
    (y x : ℝ) (ω : Ω) :
    IntegrableOn (fun r => V (r,physicalBridgePath W a t y x ω r)) (Ioo a t) := by
  refine hbi.mono' (hm.comp (measurable_id.prodMk
    (continuous_physicalBridgePath W a t y x ω).measurable)).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioo).mono fun r hr => (Real.norm_eq_abs _).trans_le (hb r hr _)

/-- The published ordered moments give the physical kernel as a
weighted Brownian bridge. This applies to the actual finite atomic
potential and its midpoint, including at start time zero. -/
theorem kernel_eq_bridge (W : PhysicalBridgeDrivingLaw μ)
    {V : ℝ × ℝ → ℝ} (hm : Measurable V) {b : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hbi : IntegrableOn b (Ioo a t)) (hb : ∀ r ∈ Ioo a t, ∀ x, |V (r,x)| ≤ b r)
    (y x : ℝ) :
    finitePointSourceKilledHeatKernel V a t y x =
      heatKernel (t-a) (x-y) * ∫ ω, Real.exp (-(∫ r in Ioo a t,
        V (r,physicalBridgePath W a t y x ω r))) ∂μ := by
  have h := heatBridgeOrderedMoments_physicalBridgePath W hm.neg hat hbi
    (fun r hr z => by simpa only [Pi.neg_apply, abs_neg] using hb r hr z) y x
  obtain ⟨M, hM⟩ := h.bounded_cost
  change pointMassHeatSeries (-V) a y t x = _
  calc
    _ = heatKernel (t-a) (x-y) * ∫ ω, Real.exp (∫ r in a..t,
        (-V) (r, physicalBridgePath W a t y x ω r)) ∂μ :=
      pointMassHeatSeries_eq_pathWeight_of_moments μ (-V) hat y x h.measurable_cost hM h.moment
    _ = _ := by
      congr 1
      exact integral_congr_ae (ae_of_all _ fun ω => by
        change Real.exp (∫ r in a..t, -V (r, physicalBridgePath W a t y x ω r)) = _
        rw [intervalIntegral.integral_of_le hat.le, integral_Ioc_eq_integral_Ioo, integral_neg])

omit [IsProbabilityMeasure μ] in
private theorem bridge_cost_measurable (W : PhysicalBridgeDrivingLaw μ)
    {V : ℝ × ℝ → ℝ} (hm : Measurable V) (a t y x : ℝ) :
    Measurable (fun ω => ∫ r in Ioo a t, V (r,physicalBridgePath W a t y x ω r)) :=
  (hm.comp (measurable_snd.prodMk (measurable_physicalBridgePath W a t y x))).stronglyMeasurable.integral_prod_right'.measurable

private theorem bridge_exp_integrable (W : PhysicalBridgeDrivingLaw μ)
    {V : ℝ × ℝ → ℝ} (hm : Measurable V) {a t : ℝ}
    (hV : ∀ r ∈ Ioo a t, ∀ z, 0 ≤ V (r,z)) (y x : ℝ) :
    Integrable (fun ω => Real.exp (-(∫ r in Ioo a t,
      V (r,physicalBridgePath W a t y x ω r)))) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (Real.continuous_exp.measurable.comp (bridge_cost_measurable W hm a t y x).neg).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (setIntegral_nonneg measurableSet_Ioo fun r hr => hV r hr _))

/-- The same bridge is used for both potentials. The comparison
exponent is the integral of a pointwise time envelope for their
difference. -/
theorem kernel_compare_of_time_envelopes (W : PhysicalBridgeDrivingLaw μ)
    {U V : ℝ × ℝ → ℝ} (hUm : Measurable U) (hVm : Measurable V) {a t : ℝ} (hat : a < t)
    {b c d : ℝ → ℝ} (hbi : IntegrableOn b (Ioo a t)) (hci : IntegrableOn c (Ioo a t))
    (hdi : IntegrableOn d (Ioo a t))
    (hU : ∀ r ∈ Ioo a t, ∀ z, 0 ≤ U (r,z) ∧ U (r,z) ≤ b r)
    (hV : ∀ r ∈ Ioo a t, ∀ z, 0 ≤ V (r,z) ∧ V (r,z) ≤ c r)
    (hd : ∀ r ∈ Ioo a t, ∀ z, |V (r,z)-U (r,z)| ≤ d r)
    (y x : ℝ) :
    let δ := ∫ r in Ioo a t, d r
    Real.exp (-δ) * finitePointSourceKilledHeatKernel U a t y x ≤
      finitePointSourceKilledHeatKernel V a t y x ∧
    finitePointSourceKilledHeatKernel V a t y x ≤
      Real.exp δ * finitePointSourceKilledHeatKernel U a t y x := by
  let δ := ∫ r in Ioo a t, d r
  let γ := physicalBridgePath W a t y x
  let f (ω : Ω) := ∫ r in Ioo a t, U (r,γ ω r)
  let g (ω : Ω) := ∫ r in Ioo a t, V (r,γ ω r)
  have hUa (r : ℝ) (hr : r ∈ Ioo a t) (z : ℝ) : |U (r,z)| ≤ b r :=
    (abs_of_nonneg (hU r hr z).1).trans_le (hU r hr z).2
  have hVa (r : ℝ) (hr : r ∈ Ioo a t) (z : ℝ) : |V (r,z)| ≤ c r :=
    (abs_of_nonneg (hV r hr z).1).trans_le (hV r hr z).2
  have hdiff (ω : Ω) : |g ω - f ω| ≤ δ := by
    have hUi := bridge_path_integrable W hUm hbi hUa y x ω
    have hVi := bridge_path_integrable W hVm hci hVa y x ω
    change |(∫ r in Ioo a t, V (r,γ ω r)) - ∫ r in Ioo a t, U (r,γ ω r)| ≤ δ
    rw [← integral_sub hVi hUi]
    exact (abs_integral_le_integral_abs).trans
      (setIntegral_mono_on (hVi.sub hUi).abs hdi measurableSet_Ioo fun r hr => hd r hr _)
  have hfi : Integrable (fun ω => Real.exp (-f ω)) μ :=
    bridge_exp_integrable W hUm (fun r hr z => (hU r hr z).1) y x
  have hgi : Integrable (fun ω => Real.exp (-g ω)) μ :=
    bridge_exp_integrable W hVm (fun r hr z => (hV r hr z).1) y x
  have hlo : Real.exp (-δ) * (∫ ω, Real.exp (-f ω) ∂μ) ≤ ∫ ω, Real.exp (-g ω) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hfi.const_mul _) hgi fun ω => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff ω)).2])
  have hhi : (∫ ω, Real.exp (-g ω) ∂μ) ≤ Real.exp δ * ∫ ω, Real.exp (-f ω) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hgi (hfi.const_mul _) fun ω => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hdiff ω)).1])
  dsimp only
  rw [kernel_eq_bridge W hUm hat hbi hUa, kernel_eq_bridge W hVm hat hci hVa]
  constructor
  · exact (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hlo (heatKernel_nonneg _ _))
  · exact (by rw [mul_left_comm (Real.exp _ )]; exact mul_le_mul_of_nonneg_left hhi (heatKernel_nonneg _ _))


private theorem invSqrt_interval {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) :
    IntegrableOn (fun r => (Real.sqrt r)⁻¹) (Ioo a t) ∧
      (∫ r in Ioo a t, (Real.sqrt r)⁻¹) ≤ 2 * Real.sqrt t := by
  have hi := integrableOn_invSqrt_pos (ha.trans hat.le)
  exact ⟨hi.mono_set (Ioo_subset_Ioo_left ha),
    (setIntegral_mono_set hi (ae_of_all _ fun r => inv_nonneg.mpr (Real.sqrt_nonneg r))
      (Eventually.of_forall (fun _ hr => Ioo_subset_Ioo_left ha hr))).trans_eq
        (integral_invSqrt_pos (ha.trans hat.le))⟩

variable {ι : Type*} [Fintype ι]

private theorem finitePotential_cap {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    {U : ℝ × ℝ → ℝ} (hU : IsFinitePointLimit m z U) {r : ℝ} (hr : 0 < r) (y : ℝ) :
    U (r,y) ∈ Icc 0 (((∑ i, m i) * kernelConstant) * (Real.sqrt r)⁻¹) := by
  obtain ⟨h₀,h₁,_⟩ := hU.2.1 r hr y
  refine ⟨h₀, (h₁.trans (finiteHeat_le_zero hm hr y)).trans_eq ?_⟩
  rw [finiteHeat_kernel_zero_invSqrt hr, mul_assoc]
  rfl

private theorem kernel_mem_Icc_of_nonneg (W : PhysicalBridgeDrivingLaw μ)
    {V : ℝ × ℝ → ℝ} (hm : Measurable V) {b : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hbi : IntegrableOn b (Ioo a t))
    (hb : ∀ r ∈ Ioo a t, ∀ z, 0 ≤ V (r,z) ∧ V (r,z) ≤ b r) (y x : ℝ) :
    finitePointSourceKilledHeatKernel V a t y x ∈ Icc 0 (heatKernel (t-a) (x-y)) := by
  rw [kernel_eq_bridge W hm hat hbi (fun r hr z =>
    (abs_of_nonneg (hb r hr z).1).trans_le (hb r hr z).2)]
  refine ⟨mul_nonneg (heatKernel_nonneg _ _) (integral_nonneg fun _ => (Real.exp_pos _).le), ?_⟩
  apply mul_le_of_le_one_right (heatKernel_nonneg _ _)
  refine (integral_mono (bridge_exp_integrable W hm (fun r hr z => (hb r hr z).1) y x)
    (integrable_const (1 : ℝ)) fun ω => ?_).trans_eq (by simp)
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (setIntegral_nonneg measurableSet_Ioo fun r hr => (hb r hr _).1))

/-- Free heat domination for the physical kernel of a constructed
finite atomic potential. -/
theorem finitePoint_kernel_mem_Icc_free (W : PhysicalBridgeDrivingLaw μ)
    {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {U : ℝ × ℝ → ℝ} (hU : IsFinitePointLimit m z U)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (y x : ℝ) :
    finitePointSourceKilledHeatKernel U a t y x ∈ Icc 0 (heatKernel (t-a) (x-y)) :=
  kernel_mem_Icc_of_nonneg W hU.1 hat ((invSqrt_interval ha hat).1.const_mul ((∑ i, m i)*kernelConstant))
    (fun _ hr z => finitePotential_cap hm hU (ha.trans_lt hr.1) z) y x

private theorem midpoint_cap {m n z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i)
    {U V : ℝ × ℝ → ℝ} (hU : IsFinitePointLimit m z U) (hV : IsFinitePointLimit n z V)
    {r : ℝ} (hr : 0 < r) (y : ℝ) :
    (V (r,y)+U (r,y))/2 ∈ Icc 0 ((((∑ i, m i)+(∑ i, n i))*kernelConstant/2)*(Real.sqrt r)⁻¹) := by
  have hu := finitePotential_cap hm hU hr y
  have hv := finitePotential_cap hn hV hr y
  exact ⟨div_nonneg (add_nonneg hv.1 hu.1) (by norm_num),
    (div_le_div_of_nonneg_right (add_le_add hv.2 hu.2) (by norm_num)).trans_eq (by ring)⟩

/-- Free heat domination also holds for the physical midpoint kernel
that represents the finite first strength quotient. -/
theorem finitePoint_midpoint_kernel_mem_Icc_free (W : PhysicalBridgeDrivingLaw μ)
    {m n z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i)
    {U V : ℝ × ℝ → ℝ} (hU : IsFinitePointLimit m z U) (hV : IsFinitePointLimit n z V)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (y x : ℝ) :
    finitePointSourceKilledHeatKernel (fun p => (V p+U p)/2) a t y x ∈
      Icc 0 (heatKernel (t-a) (x-y)) :=
  kernel_mem_Icc_of_nonneg W ((hV.1.add hU.1).div_const 2) hat
    ((invSqrt_interval ha hat).1.const_mul (((∑ i, m i)+(∑ i, n i))*kernelConstant/2))
    (fun _ hr z => midpoint_cap hm hn hU hV (ha.trans_lt hr.1) z) y x

private theorem enlarge_kernel_comparison {δ D k l : ℝ} (h : δ ≤ D) (hk : 0 ≤ k)
    (hl : Real.exp (-δ) * k ≤ l ∧ l ≤ Real.exp δ * k) :
    Real.exp (-D) * k ≤ l ∧ l ≤ Real.exp D * k :=
  ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h)) hk).trans hl.1,
    hl.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) hk)⟩

/-- Compare the physical kernels for a single atomic perturbation
using its free Gaussian bound. The comparison exponent stays finite
at zero and vanishes at the initial time used for a restart. -/
theorem finitePoint_oneAtom_kernel_compare (W : PhysicalBridgeDrivingLaw μ)
    {m n z : ι → ℝ} {j : ι} (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i)
    (hj : ∀ i, i ≠ j → n i = m i) {U V : ℝ × ℝ → ℝ}
    (hU : IsFinitePointLimit m z U) (hV : IsFinitePointLimit n z V)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (y x : ℝ) :
    let δ := 2 * kernelConstant * Real.sqrt t * |n j-m j|
    Real.exp (-δ) * finitePointSourceKilledHeatKernel U a t y x ≤
      finitePointSourceKilledHeatKernel V a t y x ∧
    finitePointSourceKilledHeatKernel V a t y x ≤
      Real.exp δ * finitePointSourceKilledHeatKernel U a t y x := by
  let d := fun r => (|n j-m j| * kernelConstant) * (Real.sqrt r)⁻¹
  obtain ⟨hi, hb⟩ := invSqrt_interval ha hat
  have hκ : 0 ≤ kernelConstant := by unfold kernelConstant; positivity
  have hd (r : ℝ) (hr : r ∈ Ioo a t) (y : ℝ) : |V (r,y)-U (r,y)| ≤ d r := by
    have hr₀ := ha.trans_lt hr.1
    exact (finitePointLimit_oneAtom_abs_difference hm hn hj hU hV hr₀ y).trans <|
      (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr₀ _) (abs_nonneg _)).trans_eq (by
        rw [finiteHeat_kernel_zero_invSqrt hr₀]; dsimp [d, kernelConstant]; ring)
  have hc := kernel_compare_of_time_envelopes W hU.1 hV.1 hat
    (hi.const_mul ((∑ i, m i)*kernelConstant)) (hi.const_mul ((∑ i, n i)*kernelConstant))
    (hi.const_mul (|n j-m j| * kernelConstant))
    (fun r hr z => finitePotential_cap hm hU (ha.trans_lt hr.1) z)
    (fun r hr z => finitePotential_cap hn hV (ha.trans_lt hr.1) z)
    hd y x
  refine enlarge_kernel_comparison ?_ (finitePoint_kernel_mem_Icc_free W hm hU ha hat y x).1 hc
  change (∫ r in Ioo a t, d r) ≤ _
  rw [show d = _ from rfl, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) hκ)).trans_eq (by ring)

/-- The midpoint perturbation satisfies the same comparison bound as
the full perturbation. This is the comparison needed for the first
quotient in the mixed source. -/
theorem finitePoint_oneAtom_midpoint_kernel_compare (W : PhysicalBridgeDrivingLaw μ)
    {m n z : ι → ℝ} {j : ι} (hm : ∀ i, 0 ≤ m i) (hn : ∀ i, 0 ≤ n i)
    (hj : ∀ i, i ≠ j → n i = m i) {U V : ℝ × ℝ → ℝ}
    (hU : IsFinitePointLimit m z U) (hV : IsFinitePointLimit n z V)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (y x : ℝ) :
    let δ := 2 * kernelConstant * Real.sqrt t * |n j-m j|
    Real.exp (-δ) * finitePointSourceKilledHeatKernel U a t y x ≤
      finitePointSourceKilledHeatKernel (fun p => (V p+U p)/2) a t y x ∧
    finitePointSourceKilledHeatKernel (fun p => (V p+U p)/2) a t y x ≤
      Real.exp δ * finitePointSourceKilledHeatKernel U a t y x := by
  let d := fun r => (|n j-m j| * kernelConstant) * (Real.sqrt r)⁻¹
  obtain ⟨hi, hb⟩ := invSqrt_interval ha hat
  have hκ : 0 ≤ kernelConstant := by unfold kernelConstant; positivity
  have hd (r : ℝ) (hr : r ∈ Ioo a t) (y : ℝ) : |(V (r,y)+U (r,y))/2-U (r,y)| ≤ d r := by
    rw [show (V (r,y)+U (r,y))/2-U (r,y) = (V (r,y)-U (r,y))/2 by ring, abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hr₀ := ha.trans_lt hr.1
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans <|
      (finitePointLimit_oneAtom_abs_difference hm hn hj hU hV hr₀ y).trans <|
      (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero hr₀ _) (abs_nonneg _)).trans_eq (by
        rw [finiteHeat_kernel_zero_invSqrt hr₀]; dsimp [d, kernelConstant]; ring)
  have hc := kernel_compare_of_time_envelopes W hU.1 ((hV.1.add hU.1).div_const 2) hat
    (hi.const_mul ((∑ i, m i)*kernelConstant))
    (hi.const_mul (((∑ i, m i)+(∑ i, n i))*kernelConstant/2))
    (hi.const_mul (|n j-m j| * kernelConstant))
    (fun r hr z => finitePotential_cap hm hU (ha.trans_lt hr.1) z)
    (fun r hr z => midpoint_cap hm hn hU hV (ha.trans_lt hr.1) z) hd y x
  refine enlarge_kernel_comparison ?_ (finitePoint_kernel_mem_Icc_free W hm hU ha hat y x).1 hc
  change (∫ r in Ioo a t, d r) ≤ _
  rw [show d = _ from rfl, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) hκ)).trans_eq (by ring)


/-- The physical kernel with a measurable zero extension away from
ordered, nonnegative start and end times. -/
noncomputable def kernelOn (V : ℝ × ℝ → ℝ) (a t y x : ℝ) : ℝ :=
  if 0 ≤ a ∧ a < t then finitePointSourceKilledHeatKernel V a t y x else 0

omit [IsProbabilityMeasure μ] in
private theorem measurable_moving_bridge {σ : Type*} [MeasurableSpace σ]
    (W : PhysicalBridgeDrivingLaw μ) {a t y x : σ → ℝ}
    (ha : Measurable a) (ht : Measurable t) (hy : Measurable y) (hx : Measurable x) :
    Measurable (fun p : (σ × Ω) × ℝ =>
      physicalBridgePath W (a p.1.1) (t p.1.1) (y p.1.1) (x p.1.1) p.1.2 p.2) := by
  let π : (σ × Ω) × ℝ → σ := fun p => p.1.1
  have hπ : Measurable π := measurable_fst.comp measurable_fst
  have ha' := ha.comp hπ
  have ht' := ht.comp hπ
  have hy' := hy.comp hπ
  have hx' := hx.comp hπ
  have hω : Measurable (fun p : (σ × Ω) × ℝ => p.1.2) := measurable_snd.comp measurable_fst
  have hr : Measurable (fun p : (σ × Ω) × ℝ => p.2 - a p.1.1) := measurable_snd.sub ha'
  have hv : Measurable (fun p : (σ × Ω) × ℝ => t p.1.1 - a p.1.1) := ht'.sub ha'
  have hB (f : ((σ × Ω) × ℝ) → ℝ) (hf : Measurable f) :
      Measurable (fun p : (σ × Ω) × ℝ => W.process (Real.toNNReal (f p)) p.1.2) :=
    W.measurable_process.comp ((continuous_real_toNNReal.measurable.comp hf).prodMk hω)
  exact ((hy'.add ((hr.div hv).mul (hx'.sub hy'))).add (hB _ hr)).sub ((hr.div hv).mul (hB _ hv))

/-- Joint measurability of the zero-extended kernel with varying
endpoints and times. This includes the three-variable kernel
needed for the time-source product in the mixed derivative. -/
theorem measurable_kernelOn {σ : Type*} [MeasurableSpace σ]
    (W : PhysicalBridgeDrivingLaw μ) {V : ℝ × ℝ → ℝ} (hVm : Measurable V)
    {B : ℝ} (hb : ∀ r > 0, ∀ z, |V (r,z)| ≤ B * (Real.sqrt r)⁻¹)
    {a t y x : σ → ℝ} (ha : Measurable a) (ht : Measurable t)
    (hy : Measurable y) (hx : Measurable x) :
    Measurable (fun p => kernelOn V (a p) (t p) (y p) (x p)) := by
  let S : Set ((σ × Ω) × ℝ) := {p | a p.1.1 < p.2 ∧ p.2 < t p.1.1}
  let f : (σ × Ω) × ℝ → ℝ := fun p =>
    V (p.2,physicalBridgePath W (a p.1.1) (t p.1.1) (y p.1.1) (x p.1.1) p.1.2 p.2)
  let g (p : σ × Ω) := ∫ r in Ioo (a p.1) (t p.1), f (p,r)
  have hm : Measurable f := hVm.comp
    (measurable_snd.prodMk (measurable_moving_bridge W ha ht hy hx))
  have hS : MeasurableSet S :=
    (measurableSet_lt (ha.comp (measurable_fst.comp measurable_fst)) measurable_snd).inter
      (measurableSet_lt measurable_snd (ht.comp (measurable_fst.comp measurable_fst)))
  have hgm : Measurable g := by
    have he (p : σ × Ω) : g p = ∫ r, S.indicator f (p,r) := by
      change (∫ r in Ioo (a p.1) (t p.1), f (p,r)) = _
      rw [← integral_indicator measurableSet_Ioo]
      exact integral_congr_ae (ae_of_all _ fun r => by simp [indicator_apply, S, mem_Ioo])
    have h' : g = fun p => ∫ r, S.indicator f (p,r) := funext he
    rw [h']
    exact (hm.indicator hS).stronglyMeasurable.integral_prod_right'.measurable
  let k (p : σ) := heatKernel (t p-a p) (x p-y p) * ∫ ω, Real.exp (-g (p,ω)) ∂μ
  have hkm : Measurable k := (measurable_heatKernel_pair.comp ((ht.sub ha).prodMk (hx.sub hy))).mul
    (Real.continuous_exp.measurable.comp hgm.neg).stronglyMeasurable.integral_prod_right'.measurable
  have hgood : MeasurableSet {p | 0 ≤ a p ∧ a p < t p} :=
    (measurableSet_le measurable_const ha).inter (measurableSet_lt ha ht)
  have heq (p : σ) : kernelOn V (a p) (t p) (y p) (x p) =
      {p | 0 ≤ a p ∧ a p < t p}.indicator k p := by
    by_cases hp : 0 ≤ a p ∧ a p < t p
    · rw [kernelOn, if_pos hp, indicator_of_mem (show p ∈ {p | 0 ≤ a p ∧ a p < t p} from hp)]
      exact kernel_eq_bridge W hVm hp.2 ((invSqrt_interval hp.1 hp.2).1.const_mul B)
        (fun r hr z => hb r (hp.1.trans_lt hr.1) z) (y p) (x p)
    · rw [kernelOn, if_neg hp, indicator_of_notMem (show p ∉ {p | 0 ≤ a p ∧ a p < t p} from hp)]
  exact (funext heq).symm ▸ (hkm.indicator hgood)


theorem kernelOn_eq {V : ℝ × ℝ → ℝ} {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) (y x : ℝ) :
    kernelOn V a t y x = finitePointSourceKilledHeatKernel V a t y x := if_pos ⟨ha,hat⟩

private theorem measurable_profile_kernel {σ : Type*} [MeasurableSpace σ]
    (W : PhysicalBridgeDrivingLaw μ)
    {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {U : ℝ × ℝ → ℝ} (hU : IsFinitePointLimit m z U)
    {a t y x : σ → ℝ} (ha : Measurable a) (ht : Measurable t)
    (hy : Measurable y) (hx : Measurable x) :
    Measurable (fun p => kernelOn U (a p) (t p) (y p) (x p)) :=
  measurable_kernelOn W hU.1 (fun _ hr x =>
    (abs_of_nonneg (finitePotential_cap hm hU hr x).1).trans_le (finitePotential_cap hm hU hr x).2) ha ht hy hx

/-- The physical propagation of an integrable signed initial
difference contracts its L1 norm. -/
theorem finitePoint_kernel_action_l1 (W : PhysicalBridgeDrivingLaw μ)
    {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {U : ℝ × ℝ → ℝ} (hU : IsFinitePointLimit m z U)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) {f : ℝ → ℝ} (hfm : Measurable f) (hf : Integrable f) :
    Integrable (fun x => ∫ y, kernelOn U a t y x * f y) ∧
      (∫ x, |∫ y, kernelOn U a t y x * f y|) ≤ ∫ y, |f y| := by
  let g (x : ℝ) := ∫ y, kernelOn U a t y x * f y
  have hL (x y : ℝ) : kernelOn U a t y x ∈ Icc 0 (heatKernel (t-a) (x-y)) := by
    rw [kernelOn_eq ha hat]
    exact finitePoint_kernel_mem_Icc_free W hm hU ha hat y x
  have hKm : Measurable (fun p : ℝ × ℝ => kernelOn U a t p.2 p.1) :=
    measurable_profile_kernel W hm hU measurable_const measurable_const measurable_snd measurable_fst
  have hgm : Measurable g :=
    (hKm.mul (hfm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hstep (x : ℝ) : |g x| ≤ heatFlow (fun y => |f y|) (t-a) x := by
    have hι : Integrable (fun y => heatKernel (t-a) (x-y) * |f y|) := by
      refine (hf.abs.const_mul (heatKernel (t-a) 0)).mono'
        (((continuous_heatKernel (sub_pos.mpr hat)).measurable.comp
          (measurable_const.sub measurable_id)).mul hfm.abs).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right (heatKernel_le_at_zero (sub_pos.mpr hat) _) (abs_nonneg _)
    have hp (y : ℝ) : |kernelOn U a t y x * f y| ≤ heatKernel (t-a) (x-y) * |f y| := by
      rw [abs_mul, abs_of_nonneg (hL x y).1]
      exact mul_le_mul_of_nonneg_right (hL x y).2 (abs_nonneg _)
    have hχ : Integrable (fun y => kernelOn U a t y x * f y) :=
      hι.mono' ((hKm.comp (measurable_const.prodMk measurable_id)).mul hfm).aestronglyMeasurable
        (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hp y))
    rw [heatFlow, if_pos (sub_pos.mpr hat)]
    exact (abs_integral_le_integral_abs).trans (integral_mono hχ.abs hι hp)
  have H := integrable_heatFlow_L1 hf.abs (t-a)
  have hi : Integrable g := H.mono' hgm.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hstep x))
  exact ⟨hi, (integral_mono hi.abs H hstep).trans_eq (integral_heatFlow_eq hf.abs _)⟩

/-- The terminal remainder from a positive restart at a with
the finite strength difference divided by the strength increment.
This supplies the quantitative input to finite_source_identity_from_restart. -/
theorem finitePoint_restart_difference_l1 (W : PhysicalBridgeDrivingLaw μ)
    {m n z : ι → ℝ} {i j : ι} (hm : ∀ k, 0 ≤ m k) (hn : ∀ k, 0 ≤ n k)
    (hj : ∀ k, k ≠ j → n k = m k) (hne : n j ≠ m j) {U V : ℝ × ℝ → ℝ}
    (hU : IsFinitePointLimit m z U) (hV : IsFinitePointLimit n z V)
    {a t : ℝ} (ha : 0 < a) (hat : a < t) :
    let f := fun y => (kernelOn V 0 a (z i) y - kernelOn U 0 a (z i) y) / (n j-m j)
    let R := fun x => ∫ y, kernelOn V a t y x * f y
    Integrable R ∧ (∫ x, |R x|) ≤
      (Real.exp (2 * kernelConstant * |n j-m j| * Real.sqrt a)-1)/|n j-m j| := by
  let δ := 2 * kernelConstant * |n j-m j| * Real.sqrt a
  let b := (Real.exp δ - 1)/|n j-m j|
  let f := fun y => (kernelOn V 0 a (z i) y - kernelOn U 0 a (z i) y)/(n j-m j)
  have hκ : 0 ≤ kernelConstant := by unfold kernelConstant; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hh : 0 < |n j-m j| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hfm : Measurable f :=
    ((measurable_profile_kernel W hn hV measurable_const measurable_const measurable_const measurable_id).sub
      (measurable_profile_kernel W hm hU measurable_const measurable_const measurable_const measurable_id)).div_const _
  have hbound (y : ℝ) : |f y| ≤ b * heatKernel a (y-z i) := by
    have hc := finitePoint_oneAtom_kernel_compare W hm hn hj hU hV le_rfl ha (z i) y
    have hfree := finitePoint_kernel_mem_Icc_free W hm hU le_rfl ha (z i) y
    simp only [sub_zero] at hfree
    have hcmp : Real.exp (-δ) * finitePointSourceKilledHeatKernel U 0 a (z i) y ≤
          finitePointSourceKilledHeatKernel V 0 a (z i) y ∧
        finitePointSourceKilledHeatKernel V 0 a (z i) y ≤
          Real.exp δ * finitePointSourceKilledHeatKernel U 0 a (z i) y := by
      simpa only [δ, mul_right_comm] using hc
    have he := abs_sub_le_of_exp_compare hδ hfree.1 hfree.2 hcmp.1 hcmp.2
    dsimp [f,b]
    rw [kernelOn_eq le_rfl ha, kernelOn_eq le_rfl ha, abs_div]
    exact (div_le_div_of_nonneg_right he hh.le).trans_eq (by ring)
  have hsym (y : ℝ) : heatKernel a (y-z i) = heatKernel a (z i-y) := by
    rw [show y-z i = -(z i-y) by ring, heatKernel_neg]
  have hG : Integrable (fun y => b * heatKernel a (y-z i)) := by
    simp only [hsym]
    exact (integrable_heatKernel_sub ha (z i)).const_mul _
  have hi : Integrable f := hG.mono' hfm.aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hbound y))
  obtain ⟨hR, hRb⟩ := finitePoint_kernel_action_l1 W hn hV ha.le hat hfm hi
  refine ⟨hR, hRb.trans ?_⟩
  refine (integral_mono hi.abs hG hbound).trans_eq ?_
  simp only [hsym, integral_const_mul, integral_heatKernel_sub ha, mul_one]
  rfl


private theorem l1_norm_eq_of_rep {f : ℝ →₁[(volume : Measure ℝ)] ℝ}
    {g : ℝ → ℝ} (hg : (f : ℝ → ℝ) =ᵐ[volume] g) : ‖f‖ = ∫ x, |g x| := by
  have hi := L1.integrable_coeFn f
  have hn := Integrable.norm_toL1 (f : ℝ → ℝ) hi
  rw [Integrable.toL1_coeFn] at hn
  have h := integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable
  exact (hn.trans (by simpa only [edist_zero_right] using h.symm)).trans
    (integral_congr_ae (hg.mono fun x hx => by rw [hx, Real.norm_eq_abs]))

/-- The actual finite atomic kernel comparisons and the positive-start
mixed variation-of-constants formula imply the exact mixed derivative.
The formula is the sole remaining analytic identity in this interface.
The estimate of its restart term and the passage to time zero are
conclusions of this theorem. -/
theorem finitePoint_hasDerivWithinAt_mixed_of_restart [DecidableEq ι]
    (W : PhysicalBridgeDrivingLaw μ) {m z : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (i j : ι) {t : ℝ} (ht : 0 < t)
    {U : ℝ → ℝ × ℝ → ℝ}
    (hU : ∀ h ≥ -(m j), IsFinitePointLimit (Function.update m j (m j+h)) z (U h))
    {P : ℝ → ℝ →₁[(volume : Measure ℝ)] ℝ}
    (hP : ∀ h ≥ -(m j), ((P h : ℝ → ℝ) =ᵐ[volume] fun x => kernelOn (U h) 0 t (z i) x))
    (hrestart : ∀ h ≥ -(m j), h ≠ 0 → ∀ a ∈ Ioo 0 t, ∀ x,
      (kernelOn (U h) 0 t (z i) x - kernelOn (U 0) 0 t (z i) x)/h =
        (∫ y, kernelOn (U h) a t y x *
          ((kernelOn (U h) 0 a (z i) y - kernelOn (U 0) 0 a (z i) y)/h)) -
        ∫ p : ℝ × ℝ, kernelOn (U h) p.1 t p.2 x *
          (((U h p - U 0 p)/h) * kernelOn (U 0) 0 p.1 (z i) p.2)
          ∂((volume.restrict (Ioc a t)).prod volume)) :
    ∃ M : ℝ →₁[(volume : Measure ℝ)] ℝ, HasDerivWithinAt P (-M) (Ici (-(m j))) 0 ∧
      ((M : ℝ → ℝ) =ᵐ[volume]
        SBM.SelectionSemigroupPairing.mixedDuhamel t (fun r x y => kernelOn (U 0) r t y x)
          (fun r y => kernelOn (U 0) 0 r (z i) y) (fun r y => kernelOn (U 0) 0 r (z j) y)) ∧
      ∀ h ≥ -(m j), h ≠ 0 → ‖slope P 0 h - (-M)‖ ≤
        4 * kernelConstant * Real.sqrt t * (Real.exp (2*kernelConstant*Real.sqrt t*|h|) - 1) := by
  let S := Ici (-(m j))
  let mₕ := fun h => Function.update m j (m j+h)
  let K := fun r x y => kernelOn (U 0) r t y x
  let Kₕ := fun h r x y => kernelOn (U h) r t y x
  let D := fun r y => kernelOn (U 0) 0 r (z i) y
  let E := fun r y => kernelOn (U 0) 0 r (z j) y
  let Aₕ := fun h r y => (U h (r,y)-U 0 (r,y))/h
  let C := 2*kernelConstant*Real.sqrt t
  have hC : 0 ≤ C := by dsimp [C, kernelConstant]; positivity
  have hκ : 0 ≤ kernelConstant := by unfold kernelConstant; positivity
  have h0 : 0 ≥ -(m j) := neg_nonpos.mpr (hm j)
  have hU₀ : IsFinitePointLimit m z (U 0) := by simpa only [add_zero, Function.update_eq_self] using hU 0 h0
  have hmₕ (h : ℝ) (hh : h ∈ S) (k : ι) : 0 ≤ mₕ h k := by
    by_cases hk : k = j
    · subst k
      have hh' : -(m j) ≤ h := hh
      simpa [mₕ] using (show 0 ≤ m j + h by linarith)
    · simpa [mₕ, Function.update_of_ne hk] using hm k
  have hsingle (h : ℝ) (k : ι) (hk : k ≠ j) : mₕ h k = m k := Function.update_of_ne hk _ _
  have hδ (h : ℝ) : mₕ h j - m j = h := by simp [mₕ]
  have hne (h : ℝ) (hh : h ∈ S \ {0}) : h ≠ 0 := fun he => hh.2 (mem_singleton_iff.mpr he)
  have hcut (h : ℝ) (hh : h ≠ 0) : mₕ h j ≠ m j := by
    intro he
    exact hh ((hδ h).symm.trans (sub_eq_zero.mpr he))
  have hKm : Measurable (fun p : ℝ × (ℝ × ℝ) => K p.1 p.2.1 p.2.2) :=
    measurable_profile_kernel W hm hU₀ measurable_fst measurable_const measurable_snd.snd measurable_snd.fst
  have hKₕm (h : ℝ) (hh : h ∈ S \ {0}) :
      Measurable (fun p : ℝ × (ℝ × ℝ) => Kₕ h p.1 p.2.1 p.2.2) :=
    measurable_profile_kernel W (hmₕ h hh.1) (hU h hh.1) measurable_fst measurable_const
      measurable_snd.snd measurable_snd.fst
  have hDm : Measurable (fun p : ℝ × ℝ => D p.1 p.2) :=
    measurable_profile_kernel W hm hU₀ measurable_const measurable_fst measurable_const measurable_snd
  have hEm : Measurable (fun p : ℝ × ℝ => E p.1 p.2) :=
    measurable_profile_kernel W hm hU₀ measurable_const measurable_fst measurable_const measurable_snd
  have hAₕm (h : ℝ) (hh : h ∈ S \ {0}) :
      Measurable (fun p : ℝ × ℝ => Aₕ h p.1 p.2) := ((hU h hh.1).1.sub hU₀.1).div_const _
  have hK (r : ℝ) (hr : r ∈ Ioo 0 t) (x y : ℝ) :
      0 ≤ K r x y ∧ K r x y ≤ heatKernel (t-r) (x-y) := by
    simpa only [K, kernelOn_eq hr.1.le hr.2] using finitePoint_kernel_mem_Icc_free W hm hU₀ hr.1.le hr.2 y x
  have hKₕ (h : ℝ) (hh : h ∈ S \ {0}) (r : ℝ) (hr : r ∈ Ioo 0 t) (x y : ℝ) :
      0 ≤ Kₕ h r x y ∧ Kₕ h r x y ≤ heatKernel (t-r) (x-y) := by
    simpa only [Kₕ, kernelOn_eq hr.1.le hr.2] using
      finitePoint_kernel_mem_Icc_free W (hmₕ h hh.1) (hU h hh.1) hr.1.le hr.2 y x
  have hD (r : ℝ) (hr : r ∈ Ioo 0 t) (y : ℝ) :
      0 ≤ D r y ∧ D r y ≤ heatKernel r (y-z i) := by
    simpa only [D, kernelOn_eq le_rfl hr.1, sub_zero] using
      finitePoint_kernel_mem_Icc_free W hm hU₀ le_rfl hr.1 (z i) y
  have hE (r : ℝ) (hr : r ∈ Ioo 0 t) (y : ℝ) :
      0 ≤ E r y ∧ E r y ≤ heatKernel r (y-z j) := by
    simpa only [E, kernelOn_eq le_rfl hr.1, sub_zero] using
      finitePoint_kernel_mem_Icc_free W hm hU₀ le_rfl hr.1 (z j) y
  have hAₕ (h : ℝ) (hh : h ∈ S \ {0}) (r : ℝ) (hr : r ∈ Ioo 0 t) (y : ℝ) :
      0 ≤ Aₕ h r y ∧ Aₕ h r y ≤ heatKernel r (y-z j) := by
    simpa only [Aₕ, hδ h] using finitePointLimit_strength_quotient_mem_Icc hm
      (hmₕ h hh.1) (hsingle h) (hcut h (hne h hh)) hU₀ (hU h hh.1) hr.1 y
  have hKc (h : ℝ) (hh : h ∈ S \ {0}) (r : ℝ) (hr : r ∈ Ioo 0 t) (x y : ℝ) :
      Real.exp (-(C*|h|)) * K r x y ≤ Kₕ h r x y ∧ Kₕ h r x y ≤ Real.exp (C*|h|) * K r x y := by
    simpa only [K, Kₕ, C, hδ h, kernelOn_eq hr.1.le hr.2] using
      finitePoint_oneAtom_kernel_compare W hm (hmₕ h hh.1) (hsingle h)
        hU₀ (hU h hh.1) hr.1.le hr.2 y x
  have hAc (h : ℝ) (hh : h ∈ S \ {0}) (r : ℝ) (hr : r ∈ Ioo 0 t) (y : ℝ) :
      Real.exp (-(C*|h|)) * E r y ≤ Aₕ h r y ∧ Aₕ h r y ≤ Real.exp (C*|h|) * E r y := by
    have heq : Aₕ h r y =
        finitePointSourceKilledHeatKernel (fun p => (U h p+U 0 p)/2) 0 r (z j) y := by
      simpa only [Aₕ, hδ h] using finitePointLimit_strength_quotient hm
        (hmₕ h hh.1) (hsingle h) (hcut h (hne h hh)) hU₀ (hU h hh.1) hr.1 y
    rw [heq]
    have hd : 2*kernelConstant*Real.sqrt r*|h| ≤ C*|h| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.2.le)
        (mul_nonneg zero_le_two hκ)) (abs_nonneg _)
    apply enlarge_kernel_comparison hd
    · exact (hE r hr y).1
    · simpa only [E, kernelOn_eq le_rfl hr.1, hδ h] using
        finitePoint_oneAtom_midpoint_kernel_compare W hm (hmₕ h hh.1) (hsingle h)
          hU₀ (hU h hh.1) le_rfl hr.1 (z j) y
  have hfinite (h : ℝ) (hh : h ∈ S \ {0}) :
      ((-slope P 0 h : ℝ →₁[(volume : Measure ℝ)] ℝ) : ℝ → ℝ) =ᵐ[volume]
        integratedSource t (kernelSource (Kₕ h) (Aₕ h) D) := by
    let F := kernelSource (Kₕ h) (Aₕ h) D
    let Q := -slope P 0 h
    have hi : Integrable F ((sourceMeasure t).prod volume) :=
      integrable_kernelSource ht (hKₕm h hh) (hAₕm h hh) hDm (hKₕ h hh) (hAₕ h hh) hD
    have hQ : (Q : ℝ → ℝ) =ᵐ[volume] fun x =>
        -((kernelOn (U h) 0 t (z i) x - kernelOn (U 0) 0 t (z i) x)/h) := by
      have he := Lp.coeFn_neg (slope P 0 h : ℝ →₁[(volume : Measure ℝ)] ℝ)
      simp only [slope_def_module, sub_zero] at he
      filter_upwards [he, Lp.coeFn_smul h⁻¹ (P h - P 0), Lp.coeFn_sub (P h) (P 0), hP h hh.1, hP 0 h0]
        with x hx₁ hx₂ hx₃ hx₄ hx₅
      simp only [Q, slope_def_module, sub_zero]
      rw [hx₁, Pi.neg_apply, hx₂, Pi.smul_apply, hx₃, Pi.sub_apply, hx₄, hx₅, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    refine finite_source_identity_from_restart (h := h) (C := C/Real.sqrt t) ht hi ?_
    intro a ha g hg
    let R := fun x => ∫ y, kernelOn (U h) a t y x *
      ((kernelOn (U h) 0 a (z i) y - kernelOn (U 0) 0 a (z i) y)/h)
    have hR : (∫ x, |R x|) ≤ (Real.exp (2*kernelConstant*|h| * Real.sqrt a)-1)/|h| := by
      simpa only [R, hδ h] using (finitePoint_restart_difference_l1 (i := i) W hm (hmₕ h hh.1)
        (hsingle h) (hcut h (hne h hh)) hU₀ (hU h hh.1) ha.1 ha.2).2
    have hrep : ((Q-g : ℝ →₁[(volume : Measure ℝ)] ℝ) : ℝ → ℝ) =ᵐ[volume] fun x => -R x := by
      filter_upwards [Lp.coeFn_sub Q g, hQ, hg] with x hx hqx hgx
      rw [hx, Pi.sub_apply, hqx, hgx, integratedSource_afterTime ha.1.le]
      have he := hrestart h hh.1 (hne h hh) a ha x
      change _ = R x - ∫ p, F (p,x) ∂((volume.restrict (Ioc a t)).prod volume) at he
      rw [he]
      ring
    rw [l1_norm_eq_of_rep hrep]
    simp only [abs_neg]
    rw [show C/Real.sqrt t = 2*kernelConstant by dsimp [C]; field_simp [(Real.sqrt_pos.mpr ht).ne']]
    exact hR
  obtain ⟨M, hder, hM, hbound⟩ := hasDerivWithinAt_mixed_strength (xi := z i) (xj := z j)
    ht hC hKm hKₕm hDm hEm hAₕm hK hKₕ hD hE hAₕ hKc hAc hfinite
  exact ⟨M, hder, hM, fun h hh hn => hbound h ⟨hh, fun he => hn (mem_singleton_iff.mp he)⟩⟩

end SBM.SelectionFiniteKernelComparison
