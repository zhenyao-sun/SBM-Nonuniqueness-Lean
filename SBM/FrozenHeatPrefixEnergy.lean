import SBM.FrozenHeatPrefixWeights
import SBM.DyadicPrefixCovariance

open Filter Function MeasureTheory ProbabilityTheory Set

namespace SBM

set_option maxHeartbeats 2400000 in
/-- The product-space energy of a finite family of stopped backward
heat tests is linear in the sum of the start-screen budgets. The
ordered overlap estimate needs only the earlier test's heated mass. -/
theorem frozenHeatPrefix_energy_bound
    {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a T : ℝ} (n : ℕ) (t h b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (ht : ∀ j < n, a ≤ t j ∧ t j ≤ T ∧ t j - a ≤ h j)
    (hh : ∀ j < n, 0 < h j) (hb : ∀ j < n, 0 ≤ b j)
    (hRatio : ∀ i < n, ∀ j ≤ i, h i / h j = (1 / 2 : ℝ) ^ (i - j))
    (hφm : ∀ j < n, Measurable (φ j))
    (hφ₀ : ∀ j < n, ∀ x, 0 ≤ φ j x) (hφ₁ : ∀ j < n, ∀ x, φ j x ≤ 1)
    (Y v : Ω × SpaceTime → ℝ) (hYm : Measurable Y) (hvm : Measurable v)
    (hY₀ : ∀ ω q x, q ∈ Ioc a T → 0 ≤ Y (ω, q, x))
    (hvY : ∀ ω q x, q ∈ Ioc a T → v (ω, q, x) ^ 2 ≤ Y (ω, q, x))
    (hSpatial : ∀ q ∈ Ioc a T, ∀ᵐ ω ∂Q, Integrable (fun x => Y (ω, q, x)))
    (hMean : ∀ i < n, ∀ q ∈ Ioc a T, q < t i →
      Integrable (fun ω => ∫ x, heatFlow (φ i) (t i - q) x * Y (ω, q, x)) Q ∧
      (∫ ω, (∫ x, heatFlow (φ i) (t i - q) x * Y (ω, q, x)) ∂Q) ≤ h i * b i + (q - a) / 2) :
    let μ := Q.prod ((volume.restrict (Ioc a T)).prod volume)
    let w := frozenHeatPrefixWeight a t h φ n
    Integrable (fun z => (w z.2 * v z) ^ 2) μ ∧
    (∫ z, (w z.2 * v z) ^ 2 ∂μ) ≤ 5 * ∑ i ∈ Finset.range n, (b i + 1 / 2) := by
  intro μ w
  let ν : Measure ℝ := volume.restrict (Ioc a T)
  let μ' := ν.prod (Q.prod (volume : Measure ℝ))
  let ψ (i : ℕ) (q x : ℝ) :=
    if a ≤ q ∧ q < t i then heatFlow (φ i) (t i - q) x else 0
  let V (i : ℕ) (z : ℝ × Ω × ℝ) :=
    (h i)⁻¹ * ψ i z.1 z.2.2 * v (z.2.1, z.1, z.2.2)
  let G (i : ℕ) (z : ℝ × Ω × ℝ) := ψ i z.1 z.2.2 * Y (z.2.1, z.1, z.2.2)
  have hSwap : Measurable (fun z : ℝ × Ω × ℝ => (z.2.1, z.1, z.2.2)) :=
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  have hψm (i : ℕ) (hi : i < n) : Measurable (fun z : ℝ × Ω × ℝ => ψ i z.1 z.2.2) :=
    Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const))
      ((measurable_heatFlow_pair (hφm i hi)).comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd.snd)) measurable_const
  have hψ (i : ℕ) (hi : i < n) (q x : ℝ) : 0 ≤ ψ i q x ∧ ψ i q x ≤ 1 := by
    unfold ψ
    split
    · refine ⟨heatFlow_nonneg_of_nonneg (hφ₀ i hi) _ _, (le_abs_self _).trans ?_⟩
      exact abs_heatFlow_le (hφm i hi) (fun x => (abs_of_nonneg (hφ₀ i hi x)).trans_le (hφ₁ i hi x)) _ _
    · norm_num
  have hGm (i : ℕ) (hi : i < n) : Measurable (G i) :=
    (hψm i hi).mul (hYm.comp hSwap)
  have hVm (i : ℕ) (hi : i < n) : Measurable (V i) :=
    ((hψm i hi).const_mul _).mul (hvm.comp hSwap)
  have hGs (i : ℕ) (hi : i < n) (q : ℝ) (hq : q ∈ Ioc a T) :
      Integrable (fun z => G i (q, z)) (Q.prod volume) ∧
      (∫ z, G i (q, z) ∂Q.prod volume) ≤
        (Ioc a (t i)).indicator (fun _ => h i * (b i + 1 / 2)) q := by
    by_cases hqt : q < t i
    · have hψq : Measurable (ψ i q) := by
        simpa [ψ, hq.1.le, hqt] using
          (measurable_heatFlow_pair (hφm i hi)).comp (measurable_const.prodMk measurable_id :
            Measurable (fun x : ℝ => (t i - q, x)))
      have hGi : Integrable (fun z => G i (q, z)) (Q.prod volume) := by
        refine (integrable_prod_iff ((hGm i hi).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 ⟨?_, ?_⟩
        · filter_upwards [hSpatial q hq] with ω hω
          exact hω.bdd_mul hψq.aestronglyMeasurable
            ⟨1, fun x => by
              change ‖ψ i q x‖ ≤ 1
              rw [Real.norm_of_nonneg (hψ i hi q x).1]
              exact (hψ i hi q x).2⟩
        · have he : (fun ω => ∫ x, ‖G i (q, ω, x)‖) =
              fun ω => ∫ x, heatFlow (φ i) (t i - q) x * Y (ω, q, x) := by
            funext ω
            apply integral_congr_ae
            exact ae_of_all _ fun x => by
              change ‖ψ i q x * Y (ω, q, x)‖ = _
              rw [Real.norm_of_nonneg (mul_nonneg (hψ i hi q x).1 (hY₀ ω q x hq))]
              simp [ψ, hq.1.le, hqt]
          change Integrable (fun ω => ∫ x, ‖G i (q, ω, x)‖) Q
          rw [he]
          exact (hMean i hi q hq hqt).1
      refine ⟨hGi, ?_⟩
      have hup : q - a ≤ h i := (sub_le_sub_right hqt.le _).trans (ht i hi).2.2
      have he (ω : Ω) : (∫ x, G i (q, ω, x)) =
          ∫ x, heatFlow (φ i) (t i - q) x * Y (ω, q, x) := by
        simp [G, ψ, hq.1.le, hqt]
      rw [integral_prod _ hGi, indicator_of_mem (show q ∈ Ioc a (t i) from ⟨hq.1, hqt.le⟩)]
      simp_rw [he]
      linarith [(hMean i hi q hq hqt).2]
    · have he : (fun z : Ω × ℝ => G i (q, z)) = 0 := by
        funext z
        simp [G, ψ, hqt]
      rw [he]
      refine ⟨integrable_zero _ _ _, ?_⟩
      have hk : 0 ≤ h i * (b i + 1 / 2) := mul_nonneg (hh i hi).le (by linarith [hb i hi])
      rw [show (∫ z : Ω × ℝ, (0 : Ω × ℝ → ℝ) z ∂Q.prod volume) = 0 by simp]
      exact indicator_nonneg (fun _ _ => hk) q
  have hν : ∀ᵐ q ∂ν, q ∈ Ioc a T := ae_restrict_mem measurableSet_Ioc
  have hG₀ (i : ℕ) (hi : i < n) (q : ℝ) (hq : q ∈ Ioc a T) (z : Ω × ℝ) :
      0 ≤ G i (q, z) := mul_nonneg (hψ i hi q z.2).1 (hY₀ z.1 q z.2 hq)
  have hBase (i : ℕ) (hi : i < n) :
      Integrable (G i) μ' ∧ (∫ z, G i z ∂μ') ≤ h i ^ 2 * (b i + 1 / 2) := by
    let K := h i * (b i + 1 / 2)
    have hK : 0 ≤ K := mul_nonneg (hh i hi).le (by linarith [hb i hi])
    have hE : Integrable ((Ioc a (t i)).indicator (fun _ => K)) ν := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      letI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
      exact (integrable_const _ (μ := ν)).integrableOn
    have hI : Integrable (G i) μ' := by
      refine (integrable_prod_iff (hGm i hi).aestronglyMeasurable).2
        ⟨hν.mono fun q hq => (hGs i hi q hq).1, ?_⟩
      refine hE.mono' (hGm i hi).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (hν.mono fun q hq => ?_)
      simp only [Real.norm_of_nonneg (hG₀ i hi q hq _), Real.norm_of_nonneg (integral_nonneg (hG₀ i hi q hq))]
      exact (hGs i hi q hq).2
    refine ⟨hI, ?_⟩
    rw [integral_prod _ hI]
    refine (integral_mono_ae hI.integral_prod_left hE (hν.mono fun q hq => (hGs i hi q hq).2)).trans ?_
    change (∫ q in Ioc a T, (Ioc a (t i)).indicator (fun _ => K) q) ≤ _
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right (ht i hi).2.1), setIntegral_const, smul_eq_mul]
    rw [show volume.real (Ioc a (t i)) = t i - a by
      simp [measureReal_def, Real.volume_Ioc, sub_nonneg.mpr (ht i hi).1]]
    exact (mul_le_mul_of_nonneg_right (ht i hi).2.2 hK).trans_eq (by dsimp only [K]; ring)
  have hPt : ∀ᵐ z ∂μ', z.1 ∈ Ioc a T :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
      (hν.mono fun q hq => ae_of_all _ fun _ => hq)
  have hP (i j : ℕ) (hi : i < n) (hj : j < n) : ∀ᵐ z ∂μ',
      0 ≤ V i z * V j z ∧ V i z * V j z ≤ (h i * h j)⁻¹ * G i z := by
    filter_upwards [hPt] with z hz
    have hInv : 0 ≤ (h i * h j)⁻¹ := inv_nonneg.mpr (mul_nonneg (hh i hi).le (hh j hj).le)
    have he : V i z * V j z = (h i * h j)⁻¹ *
        (ψ i z.1 z.2.2 * (ψ j z.1 z.2.2 * v (z.2.1, z.1, z.2.2) ^ 2)) := by
      simp only [V, mul_inv_rev]
      ring
    rw [he]
    refine ⟨mul_nonneg hInv (mul_nonneg (hψ i hi z.1 z.2.2).1
      (mul_nonneg (hψ j hj z.1 z.2.2).1 (sq_nonneg _))), mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (hψ i hi z.1 z.2.2).1) hInv⟩
    exact (mul_le_of_le_one_left (sq_nonneg _) (hψ j hj z.1 z.2.2).2).trans
      (hvY z.2.1 z.1 z.2.2 hz)
  have hVij (i j : ℕ) (hi : i < n) (hj : j < n) :
      Integrable (fun z => V i z * V j z) μ' :=
    ((hBase i hi).1.const_mul ((h i * h j)⁻¹)).mono'
      ((hVm i hi).mul (hVm j hj)).aestronglyMeasurable
      ((hP i j hi hj).mono fun z hz => by rw [Real.norm_of_nonneg hz.1]; exact hz.2)
  have hV₂ (i : ℕ) (hi : i < n) : MemLp (V i) 2 μ' :=
    (memLp_two_iff_integrable_sq (hVm i hi).aestronglyMeasurable).2
      (by simpa only [pow_two] using hVij i i hi hi)
  have hCov (i : ℕ) (hi : i < n) (j : ℕ) (hj : j ≤ i) :
      |∫ z, V i z * V j z ∂μ'| ≤ (1 / 2 : ℝ) ^ (i - j) * (b i + 1 / 2) := by
    have hj' := hj.trans_lt hi
    have hPij := hP i j hi hj'
    have hInv := inv_nonneg.mpr (mul_nonneg (hh i hi).le (hh j hj').le)
    rw [abs_of_nonneg (integral_nonneg_of_ae (hPij.mono fun _ h => h.1)), ← hRatio i hi j hj]
    calc
      _ ≤ ∫ z, (h i * h j)⁻¹ * G i z ∂μ' :=
        integral_mono_ae (hVij i j hi hj') ((hBase i hi).1.const_mul _) (hPij.mono fun _ h => h.2)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hBase i hi).2 hInv).trans_eq (by
          field_simp [(hh i hi).ne', (hh j hj').ne'])
  have hSum : MemLp (fun z => ∑ i ∈ Finset.range n, V i z) 2 μ' :=
    memLp_finset_sum _ fun i hi => hV₂ i (Finset.mem_range.mp hi)
  have hSumB := dyadic_secondMoment_prefix_le V (fun i => b i + 1 / 2) n hV₂
    (fun i hi => by linarith [hb i hi]) hCov
  let e : Ω × ℝ × ℝ ≃ᵐ ℝ × Ω × ℝ :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc)
  have heM : MeasurePreserving e μ μ' :=
    (measurePreserving_prodAssoc Q ν (volume : Measure ℝ)).symm.trans
      (((Measure.measurePreserving_swap (μ := Q) (ν := ν)).prod (MeasurePreserving.id _)).trans
        (measurePreserving_prodAssoc ν Q volume))
  have hEq (z : Ω × SpaceTime) : (∑ i ∈ Finset.range n, V i (e z)) = w z.2 * v z := by
    change (∑ i ∈ Finset.range n, (h i)⁻¹ * ψ i z.2.1 z.2.2 * v z) = _
    rw [← Finset.sum_mul]
    rfl
  refine ⟨?_, ?_⟩
  · apply (heM.integrable_comp_of_integrable hSum.integrable_sq).congr
    exact ae_of_all _ fun z => congrArg (· ^ 2) (hEq z)
  · have he := heM.integral_comp e.measurableEmbedding (fun z => (∑ i ∈ Finset.range n, V i z) ^ 2)
    exact (integral_congr_ae (ae_of_all _ fun z => congrArg (· ^ 2) (hEq z).symm)).trans_le
      (he.trans_le hSumB)

end SBM
