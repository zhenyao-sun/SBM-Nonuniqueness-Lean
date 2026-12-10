import SBM.SelectionInteriorResponse
import SBM.SelectionSignLaw

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace SBM.SelectionSeparationProtocol

open SBM.SelectionFiniteSeparationTest SBM.SelectionLaterResponseBounds
open SBM.SelectionSignLaw SBM.SelectionSignProjection

/-- Constants of the local estimates, independent of the step size
and its regularization parameter. -/
structure ResponseConstants where
  lowerMass : ℝ
  upperMass : ℝ
  stopScale : ℝ
  κ : ℝ
  tailRate : ℝ
  tailPower : ℝ
  tailConstant : ℝ
  interiorPower : ℝ
  interiorConstant : ℝ
  lowerMass_pos : 0 < lowerMass
  upperMass_pos : 0 < upperMass
  stopScale_pos : 0 < stopScale
  tailRate_pos : 0 < tailRate
  tailPower_pos : 0 < tailPower
  tailConstant_nonneg : 0 ≤ tailConstant
  interiorPower_pos : 0 < interiorPower

/-- A fixed observation window and its full error budget. -/
structure ResponseWindow (C : ResponseConstants) where
  H : ℝ
  H_pos : 0 < H
  H_small : H < 1 / 3
  budget : ∀ m t : ℝ, 0 < m → m < H → H ≤ t → t ≤ 2 * H →
    1 / 10 + C.tailConstant * Real.exp (-C.tailRate * (m + t) ^ (-C.tailPower)) +
      C.interiorConstant * (m + t) ^ C.interiorPower ≤ 1 / 2

theorem responseWindow_nonempty (C : ResponseConstants) : Nonempty (ResponseWindow C) := by
  obtain ⟨H, hp, hs, hb⟩ := exists_response_window C.tailPower_pos C.interiorPower_pos
    C.tailRate_pos C.tailConstant_nonneg (D := C.interiorConstant)
  exact ⟨⟨H, hp, hs, hb⟩⟩

/-- The local inputs are cutoff loss, error mass, and the tested
comparison. The desired positive response is derived from them. -/
structure LocalResponseInputs (C : ResponseConstants) (m t R : ℝ) where
  initialMass : ℝ
  cutoffPairing : ℝ
  interiorError : ℝ
  initial_lower : C.lowerMass * m ≤ initialMass
  cutoff_lower : 1 - (1 / 10 +
    C.tailConstant * Real.exp (-C.tailRate * (m + t) ^ (-C.tailPower))) ≤ cutoffPairing
  error_upper : interiorError ≤ initialMass * C.interiorConstant * (m + t) ^ C.interiorPower
  comparison : initialMass * cutoffPairing - interiorError ≤ R

theorem local_response_lower {C : ResponseConstants} (w : ResponseWindow C)
    {m t R : ℝ} (hm : 0 < m) (hmH : m < w.H) (ht : t ∈ Icc w.H (2 * w.H))
    (I : LocalResponseInputs C m t R) : C.lowerMass / 2 * m ≤ R := by
  have hM : 0 ≤ I.initialMass := (mul_pos C.lowerMass_pos hm).le.trans I.initial_lower
  have hresp : I.initialMass * I.cutoffPairing -
      I.initialMass * (C.interiorConstant * (m + t) ^ C.interiorPower) ≤ R := by
    rw [← mul_assoc]
    linarith [I.error_upper, I.comparison]
  have h := later_response_from_losses I.initial_lower hM
    (w.budget m t hm hmH ht.1 ht.2) I.cutoff_lower hresp
  linarith

/-- Conditional survival bound integrated on a good selected event.
The local mass mean and the pre-stop threshold suffice. -/
theorem selected_survival_le {A : Type*} [mA : MeasurableSpace A] {P : Measure A}
    [IsFiniteMeasure P] {g : MeasurableSpace A} (hg : g ≤ mA)
    {G S selected : Set A} (hG : MeasurableSet[g] G) (hS : MeasurableSet[mA] S)
    (hGA : G ⊆ selected) {M : A → ℝ} (hM : Integrable M P)
    {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b)
    (hM₀ : 0 ≤ᵐ[P.restrict G] M) (hstop : ∀ᵐ p ∂P.restrict G, p ∈ S → d ≤ M p)
    (hmean : ∀ᵐ p ∂P.restrict G, (P[M | g]) p ≤ b) :
    P.real (S ∩ G) ≤ (b / d) * P.real selected := by
  have hMmean := SBM.SelectionGoodInitialEvent.selection_integral_le_of_condExp hg hG hM hmean
  have hI : Integrable (S.indicator (fun _ => (1 : ℝ))) P := (integrable_const _).indicator hS
  have hmono : (∫ p in G, S.indicator (fun _ => (1 : ℝ)) p ∂P) ≤ ∫ p in G, M p / d ∂P := by
    refine integral_mono_ae hI.integrableOn (hM.div_const d).integrableOn ?_
    filter_upwards [hM₀, hstop] with p hp hs
    by_cases h : p ∈ S
    · rw [indicator_of_mem h]
      exact (le_div_iff₀ hd).2 (by simpa only [one_mul] using hs h)
    · rw [indicator_of_notMem h]
      exact div_nonneg hp hd.le
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply hS, integral_div] at hmono
  calc
    _ ≤ (b * P.real G) / d := hmono.trans (div_le_div_of_nonneg_right hMmean hd.le)
    _ ≤ _ := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (measureReal_mono hGA) (div_nonneg hb hd.le)

/-- One observation time's protocol data. The raw response is
identified through the prior-sign test, while its conditional lower
bound is supplied by separate loss estimates. -/
structure SliceInputs {A : Type*} [mA : MeasurableSpace A] (P : Measure A)
    (g : MeasurableSpace A) (G selected : Set A) (C : ResponseConstants)
    (w : ResponseWindow C) (m t energy : ℝ) where
  stopped : Set A
  stopped_measurable : MeasurableSet[mA] stopped
  mass : A → ℝ
  mass_integrable : Integrable mass P
  mass_nonnegative : 0 ≤ᵐ[P.restrict G] mass
  stop_threshold : ∀ᵐ p ∂P.restrict G, p ∈ stopped →
    C.stopScale * w.H ^ (1 + C.κ) ≤ mass p
  mass_mean : ∀ᵐ p ∂P.restrict G, (P[mass | g]) p ≤ C.upperMass * m
  raw : A → ℝ
  raw_integrable : Integrable raw P
  local_losses : ∀ᵐ p ∂P.restrict G, Nonempty
    (LocalResponseInputs C m t ((P[raw | g]) p))
  test : A × ℝ → ℝ
  test_lp : MemLp test 2 (@Measure.prod A ℝ mA _ P (volume.restrict (Icc (-3 : ℝ) 3)))
  test_bound : ∀ p, |test p| ≤ 1
  test_gate : ∀ p, p.1 ∉ stopped ∩ G → test p = 0
  projected : A × ℝ → ℝ
  projected_lp : MemLp projected 2 (@Measure.prod A ℝ mA _ P (volume.restrict (Icc (-3 : ℝ) 3)))
  projection : (∫ p, test p * projected p ∂(@Measure.prod A ℝ mA _ P (volume.restrict (Icc (-3 : ℝ) 3)))) =
    ∫ p in G, raw p ∂P
  energy_identity : (∫ p, projected p ^ 2 ∂(@Measure.prod A ℝ mA _ P (volume.restrict (Icc (-3 : ℝ) 3)))) =
    energy

/-- Uniform observation norm constant from the width-six rectangle. -/
noncomputable def testConstant {C : ResponseConstants} (w : ResponseWindow C) : ℝ :=
  6 * (C.upperMass / (C.stopScale * w.H ^ (1 + C.κ)))

theorem testConstant_pos {C : ResponseConstants} (w : ResponseWindow C) : 0 < testConstant w := by
  unfold testConstant
  exact mul_pos (by norm_num)
    (div_pos C.upperMass_pos (mul_pos C.stopScale_pos (Real.rpow_pos_of_pos w.H_pos _)))

theorem slice_energy_lower {A : Type*} [mA : MeasurableSpace A] {P : Measure[mA] A}
    [IsFiniteMeasure P] {g : MeasurableSpace A} (hg : g ≤ mA)
    {G selected : Set A} (hG : MeasurableSet[g] G) (hGA : G ⊆ selected)
    {C : ResponseConstants} (w : ResponseWindow C) {m t energy p₀ : ℝ}
    (hm : 0 < m) (hmH : m < w.H) (hp₀ : 0 < p₀) (ht : t ∈ Icc w.H (2 * w.H))
    (hgood : p₀ * P.real selected ≤ P.real G)
    (I : @SliceInputs A mA P g G selected C w m t energy) :
    (((C.lowerMass / 2 * p₀) ^ 2 / testConstant w) * (m * P.real selected)) ≤ energy := by
  let R := @SliceInputs.raw A mA P g G selected C w m t energy I
  have hcond : ∀ᵐ p ∂P.restrict G, C.lowerMass / 2 * m ≤
      condExp (m₀ := mA) g P R p :=
    (@SliceInputs.local_losses A mA P g G selected C w m t energy I).mono
      fun _ ⟨L⟩ => local_response_lower w hm hmH ht L
  have hlower := SBM.SelectionGoodInitialEvent.selection_integral_ge_of_condExp hg hG
    (@SliceInputs.raw_integrable A mA P g G selected C w m t energy I) hcond
  let f := @SliceInputs.test A mA P g G selected C w m t energy I
  let Δ := @SliceInputs.projected A mA P g G selected C w m t energy I
  have hpair : (C.lowerMass / 2 * p₀) * (m * P.real selected) ≤
      ∫ p, f p * Δ p ∂(@Measure.prod A ℝ mA _ P (volume.restrict (Icc (-3 : ℝ) 3))) := by
    have heq : (∫ p, f p * Δ p ∂(@Measure.prod A ℝ mA _ P
        (volume.restrict (Icc (-3 : ℝ) 3)))) = ∫ p in G, R p ∂P :=
      @SliceInputs.projection A mA P g G selected C w m t energy I
    rw [heq]
    exact (le_of_eq (by ring : C.lowerMass / 2 * p₀ * (m * P.real selected) =
      (C.lowerMass / 2 * m) * (p₀ * P.real selected))).trans
      ((mul_le_mul_of_nonneg_left hgood (by have := C.lowerMass_pos; positivity)).trans hlower)
  have hd := mul_pos C.stopScale_pos (Real.rpow_pos_of_pos w.H_pos (1 + C.κ))
  have hsurv := selected_survival_le (mA := mA) hg hG
    (@SliceInputs.stopped_measurable A mA P g G selected C w m t energy I)
    hGA (@SliceInputs.mass_integrable A mA P g G selected C w m t energy I) hd
    (mul_nonneg C.upperMass_pos.le hm.le)
    (@SliceInputs.mass_nonnegative A mA P g G selected C w m t energy I)
    (@SliceInputs.stop_threshold A mA P g G selected C w m t energy I)
    (@SliceInputs.mass_mean A mA P g G selected C w m t energy I)
  have hnorm := @gated_test_size A mA P _
    (@SliceInputs.stopped A mA P g G selected C w m t energy I ∩ G)
    ((@SliceInputs.stopped_measurable A mA P g G selected C w m t energy I).inter (hg G hG))
    f (@SliceInputs.test_bound A mA P g G selected C w m t energy I)
    (@SliceInputs.test_gate A mA P g G selected C w m t energy I)
  have hsize := hnorm.trans (mul_le_mul_of_nonneg_left hsurv (show 0 ≤ (6 : ℝ) by norm_num))
  rw [← @SliceInputs.energy_identity A mA P g G selected C w m t energy I]
  refine @separationTest_sq (A × ℝ) (@Prod.instMeasurableSpace A ℝ mA _)
    (@Measure.prod A ℝ mA _ P (volume.restrict (Icc (-3 : ℝ) 3))) f Δ (@SliceInputs.test_lp A mA P g G selected C w m t energy I)
    (@SliceInputs.projected_lp A mA P g G selected C w m t energy I)
    (m * P.real selected) (C.lowerMass / 2 * p₀) (testConstant w)
    (mul_nonneg hm.le measureReal_nonneg)
    (mul_pos (by have := C.lowerMass_pos; positivity) hp₀) (testConstant_pos w) hpair ?_
  exact hsize.trans_eq (by unfold testConstant; ring)

/-- The finite separation constant depends on the common window,
the good-event probability, and the uniform retained frequency. -/
noncomputable def separationConstant {C : ResponseConstants} (w : ResponseWindow C)
    (p₀ frequency : ℝ) : ℝ :=
  (1 / 2) * w.H * ((C.lowerMass / 2 * p₀) ^ 2 / testConstant w) * frequency

theorem separationConstant_pos {C : ResponseConstants} (w : ResponseWindow C)
    {p₀ frequency : ℝ} (hp₀ : 0 < p₀) (hfreq : 0 < frequency) :
    0 < separationConstant w p₀ frequency := by
  have := w.H_pos
  have := C.lowerMass_pos
  have := testConstant_pos w
  unfold separationConstant
  positivity

/-- End-to-end finite-grid separation. The exact pair law gives
orthogonality, while the slice data supply only measurable tests,
conditional loss estimates, and the representation of the sign
projection in the observation norm. -/
theorem finite_protocol_separation {Ω Base E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Base] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} {μ : Measure Base} [IsFiniteMeasure μ] {n : ℕ}
    {Z : Ω → Base} {S T : Ω → Signs n} {V : Base × Signs n → E}
    (hlaw : HasLaw (fun ω => (Z ω, S ω, T ω)) (μ.prod ((fairSigns n).prod (fairSigns n))) P)
    (hV : ∀ s, StronglyMeasurable (fun ω => V (ω, s)))
    (h₂ : ∀ s, MemLp (fun ω => V (ω, s)) 2 μ)
    {C : ResponseConstants} (w : ResponseWindow C) {m p₀ frequency : ℝ}
    (hm : 0 < m) (hmH : m < w.H) (hp₀ : 0 < p₀)
    (hgrid : (n : ℝ) * m ≤ 1 / 4)
    {G selected : Fin n → Set (Base × Signs n)} {g : Fin n → MeasurableSpace (Base × Signs n)}
    (hg : ∀ i, g i ≤ (inferInstance : MeasurableSpace (Base × Signs n)))
    (hG : ∀ i, MeasurableSet[g i] (G i)) (hGA : ∀ i, G i ⊆ selected i)
    (hgood : ∀ i, p₀ * (μ.prod (fairSigns n)).real (selected i) ≤
      (μ.prod (fairSigns n)).real (G i))
    (hfrequency : frequency ≤ m * ∑ i : Fin n, (μ.prod (fairSigns n)).real (selected i))
    {energy : Fin n → ℝ → ℝ}
    (hEi : ∀ i, IntervalIntegrable (energy i) volume 1 3)
    (hE₀ : ∀ i, 0 ≤ᵐ[volume.restrict (Ioc (1 : ℝ) 3)] energy i)
    (hE : ∀ i, (∫ t in (1 : ℝ)..3, energy i t) =
      ∫ p, ‖branchDifference n i.val (fun s => V (p.1, s)) p.2‖ ^ 2 ∂μ.prod (fairSigns n))
    (hslice : ∀ i : Fin n, ∀ᵐ t ∂volume.restrict (Ioc w.H (2 * w.H)), Nonempty
      (SliceInputs (μ.prod (fairSigns n)) (g i) (G i) (selected i) C w m t
        (energy i (1 + 4 * (i : ℝ) * m + m + t)))) :
    separationConstant w p₀ frequency ≤
      ∫ ω, ‖V (Z ω, S ω) - V (Z ω, T ω)‖ ^ 2 ∂P := by
  let k := (C.lowerMass / 2 * p₀) ^ 2 / testConstant w
  have hWin : 2 * w.H ≤ 1 := by linarith [w.H_small]
  have hEach (i : Fin n) : w.H * (k * (m * (μ.prod (fairSigns n)).real (selected i))) ≤
      ∫ t in (1 : ℝ)..3, energy i t := by
    have hL := (proposal_observation_window hm i.isLt hgrid hWin
      w.H_pos.le (by linarith [w.H_pos])).1
    have hR := (proposal_observation_window hm i.isLt hgrid hWin
      (by linarith [w.H_pos]) (le_refl (2 * w.H))).2
    refine separation_time_window_le (s := 1 + 4 * (i : ℝ) * m + m) w.H_pos hL hR
      (hEi i) (hE₀ i) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hslice i] with t ht ⟨I⟩
    exact slice_energy_lower (hg i) (hG i) (hGA i) w hm hmH hp₀ ⟨ht.1.le, ht.2⟩ (hgood i) I
  rw [distance_of_base_and_signs_law hlaw hV h₂]
  simp_rw [← hE]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hEach i)
  simp_rw [← mul_assoc] at hsum
  rw [← Finset.mul_sum] at hsum
  have hk : 0 ≤ w.H * k := mul_nonneg w.H_pos.le (div_nonneg (sq_nonneg _) (testConstant_pos w).le)
  have hl := (mul_le_mul_of_nonneg_left hfrequency hk).trans
    (show w.H * k * (m * ∑ i : Fin n, (μ.prod (fairSigns n)).real (selected i)) ≤ _ from
      by simpa only [← mul_assoc] using hsum)
  simpa only [← mul_assoc, k, separationConstant] using mul_le_mul_of_nonneg_left hl (show 0 ≤ (1 / 2 : ℝ) by norm_num)

end SBM.SelectionSeparationProtocol
