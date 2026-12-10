import SBM.SelectionGoodInitialEvent
import SBM.FrozenInitialConditioning

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A selected start has a good freeze event of probability at least
(c^2/96) times its selection probability. The two screens are the
normalized weighted gap and the terminal prefix of the lower field. -/
theorem selected_goodInitialEvent_of_mass_moments
    {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ)
    {E : Set Ω} (hE : MeasurableSet[m₁] E) (hEP : P E ≠ 0)
    {M T Y : Ω → ℝ}
    (hM : Measurable[m₁] M) (hT : Measurable[m₁] T) (hY : Measurable[m₁] Y)
    {m c A B a : ℝ} (hm : 0 < m) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMass : MemLp M 2 P[|E]) (hM₀ : 0 ≤ᵐ[P[|E]] M)
    (hMassMean : c * m ≤ ∫ ω, M ω ∂P[|E])
    (hMassSq : (∫ ω, M ω ^ 2 ∂P[|E]) ≤ 12 * m ^ 2)
    (hTi : Integrable T P[|E]) (hYi : Integrable Y P[|E])
    (hT₀ : 0 ≤ᵐ[P[|E]] T) (hY₀ : 0 ≤ᵐ[P[|E]] Y)
    (hTmean : (∫ ω, T ω ∂P[|E]) ≤ A) (hYmean : (∫ ω, Y ω ∂P[|E]) ≤ B)
    (hMT : ∀ᵐ ω ∂P[|E], M ω / m ≤ T ω)
    (haT : 4 * (A + 1) / ((c / 2) ^ 2 / 12) ≤ a)
    (haY : 4 * (B + 1) / ((c / 2) ^ 2 / 12) ≤ a) :
    let G := E ∩ {ω | (c / 2) * m ≤ M ω ∧ M ω ≤ a * m ∧ T ω ≤ a ∧ Y ω ≤ a}
    MeasurableSet[m₁] G ∧ (c ^ 2 / 96) * P.real E ≤ P.real G := by
  intro G
  let Q := P[|E]
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hEP
  let R := {ω | (c / 2) * m ≤ M ω ∧ M ω ≤ a * m ∧ T ω ≤ a ∧ Y ω ≤ a}
  have hR : MeasurableSet[m₁] R := by
    letI : MeasurableSpace Ω := m₁
    exact (measurableSet_le measurable_const hM).inter
      ((measurableSet_le hM measurable_const).inter
        ((measurableSet_le hT measurable_const).inter (measurableSet_le hY measurable_const)))
  refine ⟨hE.inter hR, ?_⟩
  have hX : MemLp (fun ω => M ω / m) 2 Q := by
    simpa only [div_eq_mul_inv] using hMass.mul_const m⁻¹
  have hXmean : c * Q.real univ ≤ ∫ ω, M ω / m ∂Q := by
    rw [measureReal_univ_eq_one, mul_one, integral_div]
    exact (le_div_iff₀ hm).2 hMassMean
  have hXsq : (∫ ω, (M ω / m) ^ 2 ∂Q) ≤ 12 * Q.real univ := by
    simp_rw [div_pow, integral_div, measureReal_univ_eq_one, mul_one]
    exact (div_le_iff₀ (sq_pos_of_pos hm)).2 hMassSq
  have hXm : @Measurable Ω ℝ mΩ _ (fun ω => M ω / m) :=
    (hM.mono hm₁ le_rfl).div_const m
  have hGood := @SelectionGoodInitialEvent.goodInitialEvent_probability Ω mΩ Q _ _ _ _
    hXm (hM₀.mono fun _ h => div_nonneg h hm.le)
    hT₀ hY₀ hX hTi hYi c 12 A B a hc (by norm_num : (0 : ℝ) < 12) hA hB
    hXmean hXsq (by simpa only [measureReal_univ_eq_one, mul_one] using hTmean)
    (by simpa only [measureReal_univ_eq_one, mul_one] using hYmean) hMT haT haY
  simp only [measureReal_univ_eq_one, mul_one, le_div_iff₀ hm, div_le_iff₀ hm] at hGood
  change _ ≤ Q.real R at hGood
  have hCond : Q.real R = (P.real E)⁻¹ * P.real G := by
    change (P[R|E]).toReal = _
    rw [cond_apply (hm₁ _ hE), ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  have hP : 0 < P.real E := ENNReal.toReal_pos hEP (measure_ne_top _ _)
  rw [hCond, ← div_eq_inv_mul] at hGood
  have hb := (le_div_iff₀ hP).1 hGood
  linarith only [hb, show ((c / 2) ^ 2 / 12 / 2) * P.real E =
    (c ^ 2 / 96) * P.real E by ring]

end SBM
