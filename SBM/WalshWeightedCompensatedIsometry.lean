import SBM.WalshCompensatedIsometry
import SBM.WalshCellMomentBudget

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

set_option maxHeartbeats 1250000 in
/-- The weighted stopped Walsh isometry under terminal size bias
requires only the deterministic cell energies, the reference fourth
moments of the coefficient and the compensated martingale identity. -/
theorem WhiteNoise.compensated_walsh_weighted_isometry (W : WhiteNoise F) (g : PredictableL2 F)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    {D : Ω → ℝ} (hD : Measurable D) (hD₀ : ∀ ω, 0 ≤ D ω)
    (hD₂ : MemLp D 2 P) (hDmean : (∫ ω, D ω ∂P) = 1)
    (k : SpaceTime → ℝ) (hk : Measurable k) (hi : Integrable (fun z => k z ^ 2) intensity)
    (v : Ω × SpaceTime → ℝ) (hv : Measurable v)
    (hg : g.val = fun p => k p.2 * v p) {M B : ℝ} (hM : 0 ≤ M)
    (hV : ∀ᵐ z ∂intensity, z.1 ∈ Ioc a t → k z ≠ 0 →
      Integrable (fun ω => v (ω, z) ^ 4) P ∧ (∫ ω, v (ω, z) ^ 4 ∂P) ≤ M)
    (hK : ∀ r ∈ Icc a t, ∀ s ∈ Icc r t,
      (∫ z in Ioc r s ×ˢ (univ : Set ℝ), k z ^ 2 ∂intensity) ≤ B * (s - r))
    (hgₐ : W.walshProcess g a =ᵐ[P] 0)
    (A : ℝ → Ω → ℝ) {L : ℝ}
    (hAa : A a = fun _ => 0)
    (hAm : ∀ r ∈ Icc a t, StronglyMeasurable[F.filtration r] (A r))
    (hAL : ∀ r ∈ Icc a t, ∀ s ∈ Icc r t, ∀ ω, |A s ω - A r ω| ≤ L * (s - r)) :
    let Q := likelihoodMeasure P D
    let ℱ : Filtration (Icc a t) mΩ := ⟨fun r => F.filtration r, fun _ _ h => F.filtration.mono h,
      fun r => F.filtration.le r⟩
    let N (r : ℝ) := W.walshProcess g r - A r
    Martingale (fun r : Icc a t => N r) ℱ Q →
    Integrable (fun ω => N t ω ^ 2) Q ∧
    (∫ ω, N t ω ^ 2 ∂Q) = ∫ ω, g.crossEnergy g t ω - g.crossEnergy g a ω ∂Q := by
  intro Q ℱ N hN
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD₂.integrable (by norm_num)) (ae_of_all _ hD₀) hDmean
  let C := ((gaussianEvenStepConstant 2 * Real.sqrt M) ^ 2 + M) * B ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hMom (r : ℝ) (hr : r ∈ Icc a t) (s : ℝ) (hs : s ∈ Icc r t) :=
    W.walsh_test_cell_moment_budget g (ha.trans hr.1) hs.1 k hk hi v hv hg hM
      (hV.mono fun z hz hq hk => hz ⟨hr.1.trans_lt hq.1, hq.2.trans hs.2⟩ hk)
  have hNi (r : ℝ) (hr : r ∈ Icc a t) : MemLp (N r) 2 Q := by
    have hW4 := (hMom a ⟨le_rfl, hat⟩ r hr).1
    have hW : MemLp (W.walshProcess g r) 4 P :=
      hW4.ae_eq (hgₐ.mono fun ω he => by simp only [he, Pi.zero_apply, sub_zero])
    have hWSq : MemLp (fun ω => W.walshProcess g r ω ^ 2) 2 P := by
      apply (memLp_two_iff_integrable_sq (hW.aemeasurable.pow_const 2).aestronglyMeasurable).mpr
      have hl : MemLp (W.walshProcess g r) ((4 : ℕ) : ℝ≥0∞) P := by simpa using hW
      have hi := hl.integrable_norm_pow'
      simpa only [← pow_mul, Nat.reduceMul] using hi.congr (ae_of_all _ fun ω => by
        simp [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ W.walshProcess g r ω ^ 4)])
    have hwQ : MemLp (W.walshProcess g r) 2 Q := by
      have hme : AEStronglyMeasurable (W.walshProcess g r) Q :=
        (((W.walshProcess_martingale g).adapted r).mono (F.filtration.le _)).aestronglyMeasurable
      apply (memLp_two_iff_integrable_sq hme).mpr
      change Integrable (fun ω => W.walshProcess g r ω ^ 2) (P.withDensity (fun ω => ENNReal.ofReal (D ω)))
      apply (integrable_withDensity_iff_integrable_smul' hD.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
      simpa only [ENNReal.toReal_ofReal (hD₀ _), smul_eq_mul] using hD₂.integrable_mul hWSq
    have hAr : MemLp (A r) 2 Q :=
      (memLp_const (L * (r - a))).mono' ((hAm r hr).mono (F.filtration.le r)).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          simpa only [Real.norm_eq_abs, hAa, sub_zero] using hAL a ⟨le_rfl, hat⟩ r hr ω)
    exact hwQ.sub hAr
  have he := W.compensated_walsh_isometry g ha hat hD hD₀ hD₂ hDmean A hC hAm hAL hNi hN
    (fun r hr s hs => by
      have h := hMom r hr s hs
      let b := ∫ z in Ioc r s ×ˢ (univ : Set ℝ), k z ^ 2 ∂intensity
      have hb : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
      have hbB : b ≤ B * (s - r) := hK r hr s hs
      have h4 : Integrable (fun ω => (W.walshProcess g s ω - W.walshProcess g r ω) ^ 4) P := by
        have hLp : MemLp (fun ω => W.walshProcess g s ω - W.walshProcess g r ω) ((4 : ℕ) : ℝ≥0∞) P :=
          by simpa using h.1
        exact hLp.integrable_norm_pow'.congr (ae_of_all _ fun ω => by
          simp only [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (W.walshProcess g s ω - W.walshProcess g r ω) ^ 4)])
      have h2 := (memLp_two_iff_integrable_sq h.2.2.1.aestronglyMeasurable).mp h.2.2.1
      refine ⟨h4, h2, (add_le_add h.2.1 h.2.2.2).trans ?_⟩
      change (gaussianEvenStepConstant 2 * Real.sqrt M * b) ^ 2 + M * b ^ 2 ≤ C * (s - r) ^ 2
      dsimp only [C]
      rw [mul_pow, ← add_mul, mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbB 2) (by positivity))
  have haQ : N a =ᵐ[Q] 0 := by
    have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [hac.ae_le hgₐ] with ω he
    simp only [N, Pi.sub_apply, he, hAa, sub_zero, Pi.zero_apply]
  have hEq : (fun ω => (N t ω - N a ω) ^ 2) =ᵐ[Q] fun ω => N t ω ^ 2 :=
    haQ.mono fun ω he => by simp only [he, Pi.zero_apply, sub_zero]
  exact ⟨(hNi t ⟨hat, le_rfl⟩).integrable_sq, (integral_congr_ae hEq).symm.trans he⟩

end SBM
