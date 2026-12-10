import SBM.PhysicalBridgePathOrderedMoments
import SBM.PointSourceOUCompact

open MeasureTheory Set

namespace SBM

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (W : PhysicalBridgeDrivingLaw μ)

omit [IsProbabilityMeasure μ] in
private theorem physicalBridge_cost_integrable {V : ℝ × ℝ → ℝ} (hV : Measurable V)
    {b : ℝ → ℝ} {a s : ℝ} (hb : IntegrableOn b (Ioo a s))
    (hVb : ∀ r ∈ Ioo a s, ∀ z, |V (r, z)| ≤ b r) (y x : ℝ) (ω : Ω) :
    IntegrableOn (fun r => V (r, physicalBridgePath W a s y x ω r)) (Ioo a s) :=
  hb.mono' (hV.comp (measurable_id.prodMk
    (continuous_physicalBridgePath W a s y x ω).measurable)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
      rw [Real.norm_eq_abs]
      exact hVb r hr _)

omit [IsProbabilityMeasure μ] in
private theorem physicalBridge_cost_measurable {V : ℝ × ℝ → ℝ} (hV : Measurable V)
    (a s y x : ℝ) :
    Measurable (fun ω => ∫ r in Ioo a s, V (r, physicalBridgePath W a s y x ω r)) := by
  have hm := hV.comp (measurable_snd.prodMk (measurable_physicalBridgePath W a s y x))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The deterministic point-mass series for a time-integrably bounded
killing potential equals the exponential weight on the physical bridge. -/
theorem finitePointSourceKilledHeatKernel_eq_physicalBridgeWeight
    {V : ℝ × ℝ → ℝ} (hV : Measurable V) {b : ℝ → ℝ} {a s : ℝ}
    (has : a < s) (hb : IntegrableOn b (Ioo a s))
    (hVb : ∀ r ∈ Ioo a s, ∀ z, |V (r, z)| ≤ b r) (y x : ℝ) :
    finitePointSourceKilledHeatKernel V a s y x =
      heatKernel (s - a) (x - y) *
        (∫ ω, Real.exp (-(∫ r in Ioo a s, V (r, physicalBridgePath W a s y x ω r))) ∂μ) := by
  have hm := heatBridgeOrderedMoments_physicalBridgePath W hV.neg has hb
    (fun r hr z => by simpa only [Pi.neg_apply, abs_neg] using hVb r hr z) y x
  obtain ⟨M, hM⟩ := hm.bounded_cost
  rw [finitePointSourceKilledHeatKernel,
    pointMassHeatSeries_eq_pathWeight_of_moments μ (-V) has y x hm.measurable_cost hM hm.moment]
  simp only [intervalIntegral.integral_of_le has.le, integral_Ioc_eq_integral_Ioo,
    integral_neg]

include W in
/-- Increasing a nonnegative killing potential decreases the physical
point-mass kernel. The comparison permits an integrable time singularity
at the initial endpoint. -/
theorem finitePointSourceKilledHeatKernel_antitone_potential
    {V U : ℝ × ℝ → ℝ} (hV : Measurable V) (hU : Measurable U)
    {b : ℝ → ℝ} {a s : ℝ} (has : a < s) (hb : IntegrableOn b (Ioo a s))
    (h₀ : ∀ r ∈ Ioo a s, ∀ z, 0 ≤ V (r, z))
    (hVU : ∀ r ∈ Ioo a s, ∀ z, V (r, z) ≤ U (r, z))
    (hUb : ∀ r ∈ Ioo a s, ∀ z, U (r, z) ≤ b r) (y x : ℝ) :
    0 ≤ finitePointSourceKilledHeatKernel U a s y x ∧
      finitePointSourceKilledHeatKernel U a s y x ≤ finitePointSourceKilledHeatKernel V a s y x := by
  have hU₀ (r : ℝ) (hr : r ∈ Ioo a s) (z : ℝ) := (h₀ r hr z).trans (hVU r hr z)
  have hU' (r : ℝ) (hr : r ∈ Ioo a s) (z : ℝ) : |U (r, z)| ≤ b r :=
    (abs_of_nonneg (hU₀ r hr z)).trans_le (hUb r hr z)
  have hV' (r : ℝ) (hr : r ∈ Ioo a s) (z : ℝ) : |V (r, z)| ≤ b r :=
    (abs_of_nonneg (h₀ r hr z)).trans_le ((hVU r hr z).trans (hUb r hr z))
  rw [finitePointSourceKilledHeatKernel_eq_physicalBridgeWeight W hU has hb hU',
    finitePointSourceKilledHeatKernel_eq_physicalBridgeWeight W hV has hb hV']
  refine ⟨mul_nonneg (heatKernel_nonneg _ _) (integral_nonneg fun _ => (Real.exp_pos _).le),
    mul_le_mul_of_nonneg_left ?_ (heatKernel_nonneg _ _)⟩
  have hi (G : ℝ × ℝ → ℝ) (hG : Measurable G)
      (hG₀ : ∀ r ∈ Ioo a s, ∀ z, 0 ≤ G (r, z)) :
      Integrable (fun ω => Real.exp (-(∫ r in Ioo a s, G (r, physicalBridgePath W a s y x ω r)))) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (physicalBridge_cost_measurable W hG a s y x).neg.exp.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (setIntegral_nonneg measurableSet_Ioo (fun r hr => hG₀ r hr _))
  apply integral_mono (hi U hU hU₀) (hi V hV h₀)
  intro ω
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (setIntegral_mono_on (physicalBridge_cost_integrable W hV hb hV' y x ω)
    (physicalBridge_cost_integrable W hU hb hU' y x ω) measurableSet_Ioo (fun r hr => hVU r hr _))

include W in
/-- Integrating a deterministic upper bound on the potential yields a
pointwise heat-kernel lower bound on a physical slab. -/
theorem finitePointSourceKilledHeatKernel_ge_free_mul_exp
    {V : ℝ × ℝ → ℝ} (hV : Measurable V) {b : ℝ → ℝ} {a s : ℝ}
    (has : a < s) (hb : IntegrableOn b (Ioo a s))
    (hVb : ∀ r ∈ Ioo a s, ∀ z, 0 ≤ V (r, z) ∧ V (r, z) ≤ b r) (y x : ℝ) :
    heatKernel (s - a) (x - y) * Real.exp (-(∫ r in Ioo a s, b r)) ≤
      finitePointSourceKilledHeatKernel V a s y x := by
  have hV' (r : ℝ) (hr : r ∈ Ioo a s) (z : ℝ) : |V (r, z)| ≤ b r := by
    rw [abs_of_nonneg (hVb r hr z).1]
    exact (hVb r hr z).2
  rw [finitePointSourceKilledHeatKernel_eq_physicalBridgeWeight W hV has hb hV']
  refine mul_le_mul_of_nonneg_left ?_ (heatKernel_nonneg _ _)
  exact exp_neg_le_integral_exp_neg_cost μ (physicalBridge_cost_measurable W hV a s y x)
    (fun ω => setIntegral_nonneg measurableSet_Ioo (fun r hr => (hVb r hr _).1))
    (fun ω => setIntegral_mono_on (physicalBridge_cost_integrable W hV hb hV' y x ω)
      hb measurableSet_Ioo (fun r hr => (hVb r hr _).2))

end SBM
