import SBM.FinitePointSourceHeatComposition
import SBM.PointSourceEarlyBridgeBounds

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SBM

private theorem heatKernel_rescaled_center_lower {a z : ℝ} (ha : 0 < a)
    (hz : |z| ≤ Real.sqrt a) : heatKernel 1 1 / Real.sqrt a ≤ heatKernel a z := by
  have hs := Real.sqrt_pos.mpr ha
  have hz' : |z / Real.sqrt a| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
    exact hz
  have hh : heatKernel 1 1 ≤ heatKernel 1 (z / Real.sqrt a) := by
    have hsq : (z / Real.sqrt a) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [← sq_abs (z / Real.sqrt a)]
      exact pow_le_pow_left₀ (abs_nonneg _) hz' _
    simp only [heatKernel, if_pos zero_lt_one]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have he : heatKernel 1 (z / Real.sqrt a) = Real.sqrt a * heatKernel a z := by
    rw [heatKernel_sq_scale hs zero_lt_one, Real.sq_sqrt ha.le, one_mul, mul_div_cancel₀ _ hs.ne']
  rw [he] at hh
  exact (div_le_div_of_nonneg_right hh hs.le).trans_eq (by field_simp)

private theorem integral_earlyCompact_constant {a c : ℝ} (ha : 0 < a) :
    (∫ _ in Icc (-Real.sqrt a) (Real.sqrt a), c / Real.sqrt a) = 2 * c := by
  rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg a]),
    smul_eq_mul]
  field_simp
  ring

/-- The archived large-time lower bound for the centered kernel. The
stochastic input is realization of the ordered bridge moments on the
early and late slabs. The kernel composition and the compact mass
integration are deterministic. -/
theorem exists_finitePointSourceKilledHeatKernel_largeTime_lower_of_bridgeMoments
    {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2)
    (Ω : Type*) [MeasurableSpace Ω] :
    ∃ B > (0 : ℝ), ∃ F : ℝ → ℝ, ∃ hF : Continuous F,
      ∃ hFB : (∀ z, F z ∈ Icc 0 B), ∃ ell ∈ Ioo (1 / 2 : ℝ) 1,
      (∀ t : ℝ≥0, ‖ouKilledL2Semigroup hF.measurable hFB t‖ = Real.exp (-ell * (t : ℝ))) ∧
      ∀ R : ℝ, ∃ c > (0 : ℝ), ∀ q > (0 : ℝ), ∀ {v : ℝ × ℝ → ℝ}, IsPointSourceLimit q 0 v →
        ∀ {s x : ℝ}, 4 ≤ q ^ 2 * s → |x| ≤ R * Real.sqrt s →
          let a := (q ^ 2)⁻¹
          (∀ z, ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ ∃ γ : Ω → ℝ → ℝ,
            (∀ ω, Measurable (γ ω)) ∧ HeatBridgeOrderedMoments μ γ (-v) 0 a 0 z) →
          (∀ z, ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ ∃ γ : Ω → ℝ → ℝ,
            (∀ ω, Measurable (γ ω)) ∧ HeatBridgeOrderedMoments μ γ (-v) a s z x ∧
              HeatBridgeOrderedMoments μ γ (fun p => (B - F (p.2 / Real.sqrt p.1)) / p.1)
                a s z x) →
          c / Real.sqrt s * (q ^ 2 * s) ^ (-ell) ≤ finitePointSourceKilledHeatKernel v 0 s 0 x := by
  obtain ⟨B, hB, F, hF, hconv, hFB, ell, hell, hn, hcompact⟩ :=
    exists_pointSourceProfile_two_sided_compact_kernel hd hd'
  refine ⟨B, hB, F, hF, hFB, ell, hell, hn, fun R => ?_⟩
  obtain ⟨L, hL, _, _, hPhys⟩ := pointSourcePhysicalStationaryKernel_two_sided_compact hcompact (max R 1)
  let E := Real.exp (-(2 / Real.sqrt (2 * Real.pi)))
  let P := heatKernel 1 1
  refine ⟨2 * (E * P) * L, mul_pos (mul_pos (by norm_num) (mul_pos (Real.exp_pos _)
    (heatKernel_pos zero_lt_one _))) hL, ?_⟩
  intro q hq v hv s x hs hx a hEarly hLate
  have hQ := sq_pos_of_pos hq
  have ha : 0 < a := inv_pos.mpr hQ
  have hs' : 4 * a ≤ s := by
    change 4 * (q ^ 2)⁻¹ ≤ s
    rw [← div_eq_mul_inv, div_le_iff₀ hQ, mul_comm s]
    exact hs
  have has : a < s := by linarith
  have hs₀ := ha.trans has
  let f (z : ℝ) := finitePointSourceKilledHeatKernel v 0 a 0 z
  let g (z : ℝ) := finitePointSourceKilledHeatKernel v a s z x
  have hf (z : ℝ) : E * heatKernel a z ≤ f z := by
    obtain ⟨μ, hμ, γ, hm, hMoment⟩ := hEarly z
    letI := hμ
    simpa only [E, f, sub_zero] using
      finitePointSourceKilledHeatKernel_early_lower_of_bridgeMoments μ γ hm hq hv hMoment
  have hg (z : ℝ) : pointSourcePhysicalStationaryKernel F B a s z x ≤ g z := by
    obtain ⟨μ, hμ, γ, hm, hfinite, hstat⟩ := hLate z
    letI := hμ
    exact pointSourcePhysicalStationaryKernel_le_finite_of_bridgeMoments
      μ γ hm hF hFB hconv hq.le ha has hv hfinite hstat
  have hf₀ (z : ℝ) : 0 ≤ f z := (mul_nonneg (Real.exp_pos _).le (heatKernel_nonneg _ _)).trans (hf z)
  have hg₀ (z : ℝ) : 0 ≤ g z :=
    (pointSourcePhysicalStationaryKernel_bounds hF.measurable hFB ha has z x).1.le.trans (hg z)
  have hgm (z : ℝ) (hz : |z| ≤ Real.sqrt a) : L / Real.sqrt s * (a / s) ^ ell ≤ g z := by
    have hz' := hz.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_right R (1 : ℝ)) (Real.sqrt_nonneg a))
    have hx' := hx.trans (mul_le_mul_of_nonneg_right (le_max_left R (1 : ℝ)) (Real.sqrt_nonneg s))
    exact (hPhys ha hs' hz' hx').1.trans (hg z)
  obtain ⟨C, hC, hCb⟩ := exists_finitePointSourceKilledHeatKernel_heat_envelope
    (a := 0) (T := a) hq.le le_rfl hv
  obtain ⟨D, hD, hDb⟩ := exists_finitePointSourceKilledHeatKernel_heat_envelope
    (a := a) (T := s) hq.le ha.le hv
  have hi : Integrable (fun z => g z * f z) := by
    refine ((integrable_heatKernel_mul_heatKernel (sub_pos.mpr has) ha x 0).const_mul (D * C)).mono'
      ?_ (ae_of_all _ fun z => ?_)
    · have hfm : Measurable f := (measurable_finitePointSourceKilledHeatKernel_joint hq.le le_rfl hv).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      have hgm : Measurable g := (measurable_finitePointSourceKilledHeatKernel_joint hq.le ha.le hv).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      exact (hgm.mul hfm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hDb s ⟨has, le_rfl⟩ z x) (hCb a ⟨ha, le_rfl⟩ 0 z) (abs_nonneg _)
        (mul_nonneg hD.le (heatKernel_nonneg _ _))).trans_eq (by simp only [sub_zero]; ring)
  let W := L / Real.sqrt s * (a / s) ^ ell
  have hW : 0 ≤ W := by
    exact mul_nonneg (div_nonneg hL.le (Real.sqrt_nonneg _))
      (Real.rpow_nonneg (div_nonneg ha.le hs₀.le) _)
  have hmin (z : ℝ) (hz : z ∈ Icc (-Real.sqrt a) (Real.sqrt a)) :
      (W * (E * P)) / Real.sqrt a ≤ g z * f z := by
    have hz' : |z| ≤ Real.sqrt a := abs_le.mpr hz
    calc
      _ = W * (E * (P / Real.sqrt a)) := by ring
      _ ≤ _ := mul_le_mul (hgm z hz')
        ((mul_le_mul_of_nonneg_left (heatKernel_rescaled_center_lower ha hz') (Real.exp_pos _).le).trans (hf z))
        (mul_nonneg (Real.exp_pos _).le (div_nonneg (heatKernel_nonneg _ _) (Real.sqrt_nonneg _))) (hg₀ z)
  have hreal : (a / s) ^ ell = (q ^ 2 * s) ^ (-ell) := by
    rw [Real.rpow_neg (mul_nonneg hQ.le hs₀.le), ← Real.inv_rpow (mul_nonneg hQ.le hs₀.le)]
    change (((q ^ 2)⁻¹) / s) ^ ell = _
    rw [mul_inv_rev, div_eq_mul_inv, mul_comm]
  rw [finitePointSourceKilledHeatKernel_comp hq.le le_rfl ha has hv]
  change 2 * (E * P) * L / Real.sqrt s * (q ^ 2 * s) ^ (-ell) ≤ ∫ z, g z * f z
  calc
    _ = 2 * (W * (E * P)) := by rw [← hreal]; dsimp [W]; ring
    _ = ∫ z in Icc (-Real.sqrt a) (Real.sqrt a), (W * (E * P)) / Real.sqrt a :=
      (integral_earlyCompact_constant ha).symm
    _ ≤ ∫ z in Icc (-Real.sqrt a) (Real.sqrt a), g z * f z :=
      setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc hmin
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun z => mul_nonneg (hg₀ z) (hf₀ z))

end SBM
