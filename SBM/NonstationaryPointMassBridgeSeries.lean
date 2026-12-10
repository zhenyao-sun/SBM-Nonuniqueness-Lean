import SBM.NonstationaryPointMassHeatSeries

open MeasureTheory Set

namespace SBM

/-- The bridge marginal between two endpoints, at the meeting point of
successive positive heat lags `u` and `v`. The arguments `x,y` are the
terminal and initial endpoints, respectively. -/
noncomputable def heatPointMassBridgeMarginal (u v x y : ℝ) : Measure ℝ :=
  volume.withDensity (fun z => ENNReal.ofReal
    (heatKernel u (x - z) * heatKernel v (z - y) / heatKernel (u + v) (x - y)))

/-- The bridge marginal is normalized by the free transition density. -/
theorem integral_heatPointMassBridgeMarginal {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (x y : ℝ) (g : ℝ → ℝ) :
    (∫ z, g z ∂heatPointMassBridgeMarginal u v x y) =
      (∫ z, heatKernel u (x - z) * heatKernel v (z - y) * g z) /
        heatKernel (u + v) (x - y) := by
  have hm : Measurable (fun z => ENNReal.ofReal
      (heatKernel u (x - z) * heatKernel v (z - y) / heatKernel (u + v) (x - y))) :=
    ((((continuous_heatKernel hu).measurable.comp (measurable_const.sub measurable_id)).mul
      ((continuous_heatKernel hv).measurable.comp (measurable_id.sub_const y))).div_const _).ennreal_ofReal
  rw [heatPointMassBridgeMarginal, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg
      (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
      (heatKernel_nonneg _ _)), smul_eq_mul]
    ring

theorem isProbabilityMeasure_heatPointMassBridgeMarginal {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (x y : ℝ) :
    IsProbabilityMeasure (heatPointMassBridgeMarginal u v x y) := by
  have h := integral_heatPointMassBridgeMarginal hu hv x y (fun _ => 1)
  simp only [mul_one, integral_heatKernel_mul_heatKernel hu hv,
    div_self (heatKernel_pos (add_pos hu hv) _).ne', integral_const, smul_eq_mul] at h
  refine ⟨(ENNReal.toReal_eq_one_iff _).mp ?_⟩
  simpa only [measureReal_def, mul_one] using h

/-- Ordered time insertions with the intermediate positions integrated
against successive free heat bridge marginals. This construction needs
only the normalized densities at finitely many times. -/
noncomputable def pointMassHeatBridgeTerm (A : ℝ × ℝ → ℝ) (a y : ℝ) :
    ℕ → ℝ → ℝ → ℝ
  | 0 => fun _ _ => 1
  | n + 1 => fun s x => ∫ r in Ioo a s, ∫ z,
      A (r, z) * pointMassHeatBridgeTerm A a y n r z
        ∂heatPointMassBridgeMarginal (s - r) (r - a) x y

theorem pointMassHeatTerm_eq_bridgeTerm (A : ℝ × ℝ → ℝ) (n : ℕ)
    {a s : ℝ} (has : a < s) (y x : ℝ) :
    pointMassHeatTerm A a y n s x =
      heatKernel (s - a) (x - y) * pointMassHeatBridgeTerm A a y n s x := by
  induction n generalizing s x with
  | zero => simp [pointMassHeatTerm, pointMassHeatBridgeTerm]
  | succ n ih =>
    rw [pointMassHeatTerm, pointMassHeatBridgeTerm, heatDuhamel, ← integral_const_mul]
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_)
    dsimp only
    rw [heatFlow, if_pos (sub_pos.mpr hr.2),
      integral_heatPointMassBridgeMarginal (sub_pos.mpr hr.2) (sub_pos.mpr hr.1),
      sub_add_sub_cancel, mul_div_cancel₀ _ (heatKernel_pos (sub_pos.mpr has) _).ne']
    apply integral_congr_ae
    exact ae_of_all _ fun z => by dsimp only; rw [ih hr.1 z]; ring

/-- The physical Dyson kernel is the free point-mass density times the
ordered bridge series for the same nonstationary coefficient. -/
theorem pointMassHeatSeries_eq_bridgeSeries (A : ℝ × ℝ → ℝ)
    {a s : ℝ} (has : a < s) (y x : ℝ) :
    pointMassHeatSeries A a y s x =
      heatKernel (s - a) (x - y) * ∑' n, pointMassHeatBridgeTerm A a y n s x := by
  simp only [pointMassHeatSeries, pointMassHeatTerm_eq_bridgeTerm _ _ has, tsum_mul_left]

end SBM
