import SBM.SelectionAnnularMass

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace SBM.SelectionTiltedMassBound

/-- After taking expectations of the localized stopped mass identity, the source
budget and the Cauchy–Schwarz drift estimate give a uniform bound, independent
of the initial scale and the mass cutoff. -/
theorem localized_mass_le {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {m T κ c B R : ℝ}
    (hm : 0 < m) (hT : 0 ≤ T) (horizon : m + T ≤ 1)
    (hκ : κ < 1) (hc : 0 < c)
    {D : ℝ → Ω → ℝ} {G : ℝ → ℝ}
    (hD : ∀ v ∈ Icc 0 T, Integrable (D v) Q)
    (hD₀ : ∀ v ∈ Icc 0 T, 0 ≤ᵐ[Q] D v)
    (hR : ∀ v ∈ Icc 0 T, (∫ ω, D v ω ∂Q) ≤ R)
    (hG : IntegrableOn G (Ioc 0 T))
    (hbound : ∀ v ∈ Ioc 0 T,
      G v ≤ (Real.sqrt (2 / c) * (m + v) ^ (-(1 + κ) / 2)) *
        (∫ ω, Real.sqrt (D v ω) ∂Q))
    (hbalance : ∀ t ∈ Icc 0 T, (∫ ω, D t ω ∂Q) ≤ B + ∫ v in Ioc 0 t, G v) :
    ∀ t ∈ Icc 0 T, (∫ ω, D t ω ∂Q) ≤
      2 * B + (2 * Real.sqrt (2 / c) / (1 - κ)) ^ 2 := by
  let F (v : ℝ) := ∫ ω, D v ω ∂Q
  let S := F '' Icc 0 T
  let L := sSup S
  let p := -(1 + κ) / 2
  let K := 2 * Real.sqrt (2 / c) / (1 - κ)
  have hS : S.Nonempty := ⟨F 0, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩
  have hSb : BddAbove S := ⟨R, by rintro _ ⟨v, hv, rfl⟩; exact hR v hv⟩
  have hLe (v : ℝ) (hv : v ∈ Icc 0 T) : F v ≤ L :=
    le_csSup hSb ⟨v, hv, rfl⟩
  have hL : 0 ≤ L := (integral_nonneg_of_ae (hD₀ 0 ⟨le_rfl, hT⟩)).trans
    (hLe 0 ⟨le_rfl, hT⟩)
  have hp : -1 < p := by dsimp [p]; linarith
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  have hmax : L ≤ B + K * Real.sqrt L := by
    apply csSup_le hS
    rintro _ ⟨t, ht, rfl⟩
    have hw : IntegrableOn (fun v : ℝ => (m + v) ^ p) (Ioc 0 t) := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1
      apply ContinuousOn.intervalIntegrable
      intro v hv
      rw [uIcc_of_le ht.1] at hv
      exact ((Real.continuousAt_rpow_const (m + v) p (Or.inl (by linarith [hv.1]))).comp
        (continuousAt_const.add continuousAt_id)).continuousWithinAt
    have hj (v : ℝ) (hv : v ∈ Icc 0 T) :
        (∫ ω, Real.sqrt (D v ω) ∂Q) ≤ Real.sqrt L := by
      have hs : Integrable (fun ω => Real.sqrt (D v ω)) Q := by
        apply ((hD v hv).add (integrable_const 1)).mono'
        · exact (Real.continuous_sqrt.measurable.comp_aemeasurable (hD v hv).aemeasurable).aestronglyMeasurable
        · filter_upwards [hD₀ v hv] with ω hω
          change ‖Real.sqrt (D v ω)‖ ≤ D v ω + 1
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          nlinarith [Real.sq_sqrt hω, sq_nonneg (Real.sqrt (D v ω) - 1)]
      let A := ∫ ω, Real.sqrt (D v ω) ∂Q
      have hsq : 0 ≤ ∫ ω, (D v ω + A ^ 2 - 2 * A * Real.sqrt (D v ω)) ∂Q := by
        apply integral_nonneg_of_ae
        filter_upwards [hD₀ v hv] with ω hω
        change 0 ≤ D v ω at hω
        change 0 ≤ D v ω + A ^ 2 - 2 * A * Real.sqrt (D v ω)
        nlinarith [sq_nonneg (Real.sqrt (D v ω) - A), Real.sq_sqrt hω]
      change 0 ≤ ∫ ω, (((D v + (fun _ : Ω => A ^ 2)) : Ω → ℝ) -
        (fun ω : Ω => (2 * A) * Real.sqrt (D v ω))) ω ∂Q at hsq
      rw [integral_sub' ((hD v hv).add (integrable_const _)) (hs.const_mul _),
        integral_add' (hD v hv) (integrable_const _), integral_const_mul, integral_const] at hsq
      simp only [measureReal_univ_eq_one, one_smul] at hsq
      change 0 ≤ F v + A ^ 2 - (2 * A) * A at hsq
      have hsq' : A ^ 2 ≤ L := by nlinarith [hLe v hv]
      exact (sq_le_sq₀ (integral_nonneg fun _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1
        ((Real.sq_sqrt hL).symm ▸ hsq')
    have hg : (∫ v in Ioc 0 t, G v) ≤ K * Real.sqrt L := by
      calc
        _ ≤ ∫ v in Ioc 0 t, (Real.sqrt (2 / c) * Real.sqrt L) * (m + v) ^ p := by
          apply integral_mono_ae (hG.mono_set (Ioc_subset_Ioc_right ht.2)) (hw.const_mul _)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          have hvT : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.trans ht.2⟩
          have hv₀ : 0 < m + v := by linarith [hv.1]
          exact (hbound v ⟨hv.1, hvT.2⟩).trans (by
            calc
              _ ≤ (Real.sqrt (2 / c) * (m + v) ^ p) * Real.sqrt L :=
                mul_le_mul_of_nonneg_left (hj v hvT) (by positivity)
              _ = _ := by ring)
        _ = (Real.sqrt (2 / c) * Real.sqrt L) * ∫ v in Ioc 0 t, (m + v) ^ p :=
          integral_const_mul _ _
        _ ≤ (Real.sqrt (2 / c) * Real.sqrt L) * ((m + t) ^ (p + 1) / (p + 1)) :=
          mul_le_mul_of_nonneg_left (SelectionAnnularMass.integral_shifted_power_le hm ht.1 hp)
            (by positivity)
        _ ≤ (Real.sqrt (2 / c) * Real.sqrt L) * (1 / (p + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right (Real.rpow_le_one (by linarith [ht.1])
            (by linarith [ht.2]) (by linarith)) (by linarith)
        _ = K * Real.sqrt L := by
          dsimp [K, p]
          field_simp; ring
    exact (hbalance t ht).trans (add_le_add_left hg B)
  intro t ht
  apply (hLe t ht).trans
  change L ≤ 2 * B + K ^ 2
  nlinarith [sq_nonneg (K - Real.sqrt L), Real.sq_sqrt hL]

/-- Fatou removes the auxiliary mass cutoff once its stopped endpoints converge. -/
theorem limit_mass_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {D : ℕ → Ω → ℝ} {d : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ n, Integrable (D n) Q) (hD₀ : ∀ n, 0 ≤ᵐ[Q] D n)
    (hd : AEStronglyMeasurable d Q) (hd₀ : 0 ≤ᵐ[Q] d)
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun n => D n ω) atTop (𝓝 (d ω)))
    (hbound : ∀ n, (∫ ω, D n ω ∂Q) ≤ C) :
    Integrable d Q ∧ (∫ ω, d ω ∂Q) ≤ C := by
  have hlin : (∫⁻ ω, ENNReal.ofReal (d ω) ∂Q) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (D n ω)) atTop ∂Q := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with ω hω
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (D n ω) ∂Q) atTop :=
        lintegral_liminf_le' (fun n => (hD n).aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le' (Frequently.of_forall fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hD n) (hD₀ n)]
        exact ENNReal.ofReal_le_ofReal (hbound n))
  have hi : Integrable d Q :=
    ⟨hd, (hasFiniteIntegral_iff_ofReal hd₀).2 (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hd₀] at hlin
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hC).1 hlin⟩

end SBM.SelectionTiltedMassBound
