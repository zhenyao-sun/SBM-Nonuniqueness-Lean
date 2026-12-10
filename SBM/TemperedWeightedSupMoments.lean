import SBM.TemperedMarginalMomentTightness
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set
open scoped ENNReal

namespace SBM

open private uniform_horizonEnvelope_bound horizonEnvelope tilesEnvelope_growth
  exp_weight_mul_linear_le from SBM.TemperedMarginalMomentTightness

private theorem bddAbove_weightedSlab (u : TemperedPathSpace) (T μ : ℝ) (hμ : 0 < μ) :
    BddAbove (range (fun a : TemperedSlab T ↦ weight μ (u.testedValue a.1.val) a.2)) := by
  obtain ⟨B, _, hB⟩ := u.uniformGrowth_toSurface.bound T hμ
  refine ⟨B, forall_mem_range.mpr fun a ↦ ?_⟩
  simpa only [weight, TemperedPathSpace.testedValue,
    TemperedSurface.asPath_of_nonneg _ a.1.property.1] using
      hB _ (mem_singleton _) (⟨a.1, a.1.property.1⟩, a.2) a.1.property.2

/-- The weighted space-time supremum is a Borel functional on tempered
paths, including the initial time. -/
theorem measurable_temperedWeightedSup
    [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]
    {T μ : ℝ} (hT : 0 ≤ T) (hμ : 0 < μ) :
    Measurable (fun u : TemperedPathSpace ↦ weightedSup μ T u.testedValue) := by
  letI : Nonempty (TemperedSlab T) := ⟨(⟨0, ⟨le_rfl, hT⟩⟩, 0)⟩
  apply measurable_of_Ioi
  intro c
  have h : (fun u : TemperedPathSpace ↦ weightedSup μ T u.testedValue) ⁻¹' Ioi c =
      ⋃ a : TemperedSlab T, {u | c < weight μ (u.testedValue a.1.val) a.2} := by
    ext u
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_setOf_eq, weightedSup]
    exact lt_ciSup_iff (bddAbove_weightedSlab u T μ hμ)
  rw [h]
  apply IsOpen.measurableSet
  apply isOpen_iUnion
  intro a
  refine isOpen_lt continuous_const (continuous_const.mul ?_)
  exact (TemperedPathSpace.continuous_testedValue.comp
    (continuous_id.prodMk (continuous_const (y := (a.1.val, a.2))))).abs

private theorem integrable_positive_rpow_of_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) (hZ₀ : ∀ ω, 0 ≤ Z ω) {p q C : ℝ} (hp : 1 ≤ p)
    (hpq : p < q) (hC : 0 ≤ C)
    (hTail : ∀ t > 0, P {ω | t < Z ω} ≤ ENNReal.ofReal (C * t ^ (-q))) :
    Integrable (fun ω ↦ Z ω ^ p) P := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  refine ⟨((Real.continuous_rpow_const hp₀.le).measurable.comp hZ).aestronglyMeasurable, ?_⟩
  have he (ω : Ω) : ‖Z ω ^ p‖ₑ = ENNReal.ofReal (Z ω ^ p) := by
    rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (Real.rpow_nonneg (hZ₀ ω) _)]
  simp only [HasFiniteIntegral, he]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul P (ae_of_all _ hZ₀) hZ.aemeasurable hp₀]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  let U : ℝ → ℝ≥0∞ := (Ioc 0 1).indicator (fun _ ↦ 1)
  let V : ℝ → ℝ≥0∞ := (Ioi 1).indicator (fun t ↦ ENNReal.ofReal (C * t ^ (p - q - 1)))
  have hUm : Measurable U := measurable_const.indicator measurableSet_Ioc
  have hU : (∫⁻ t, U t ∂(volume : Measure ℝ)) < ⊤ := by
    unfold U
    rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, one_mul]
    exact ENNReal.ofReal_lt_top
  have hV : (∫⁻ t, V t ∂(volume : Measure ℝ)) < ⊤ := by
    unfold V
    rw [lintegral_indicator measurableSet_Ioi]
    exact ((integrableOn_Ioi_rpow_of_lt (show p - q - 1 < -1 by linarith) zero_lt_one).const_mul C).lintegral_lt_top
  have hb : (∫⁻ t in Ioi 0, P {ω | t < Z ω} * ENNReal.ofReal (t ^ (p - 1))) ≤
      ∫⁻ t in Ioi (0 : ℝ), U t + V t := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ht
    by_cases ht₁ : t ≤ 1
    · have hr := Real.rpow_le_one ht₀.le ht₁ (sub_nonneg.mpr hp)
      have hP : P {ω | t < Z ω} ≤ 1 := (measure_mono (subset_univ _)).trans_eq (measure_univ)
      calc
        _ ≤ 1 * 1 := mul_le_mul' hP (ENNReal.ofReal_le_one.mpr hr)
        _ ≤ _ := by simp [U, indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht₀, ht₁⟩)]
    · have ht' : 1 < t := lt_of_not_ge ht₁
      calc
        _ ≤ ENNReal.ofReal (C * t ^ (-q)) * ENNReal.ofReal (t ^ (p - 1)) :=
          mul_le_mul_right' (hTail t ht₀) _
        _ = V t := by
          unfold V
          rw [indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht'),
            ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add ht₀]
          rw [show -q + (p - 1) = p - q - 1 by ring]
        _ ≤ _ := le_add_of_nonneg_left bot_le
  refine hb.trans_lt ((setLIntegral_le_lintegral _ _).trans_lt ?_)
  rw [lintegral_add_left hUm]
  exact ENNReal.add_lt_top.mpr ⟨hU, hV⟩

/-- Archived rectangle moments of order `q` imply the exact weighted
path supremum has every real moment of order `1 ≤ p < q`. -/
theorem integrable_temperedWeightedSup_rpow_of_rectangleMoments {ι : Type*}
    [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]
    {P : ι → Measure TemperedPathSpace} [∀ i, IsProbabilityMeasure (P i)]
    {q : ℝ} (hq : 8 < q) (hm : ArchivedMarginalRectangleMoments P q)
    (i : ι) {T μ p : ℝ} (hT : 0 ≤ T) (hμ : 0 < μ) (hp : 1 ≤ p) (hpq : p < q) :
    Integrable (fun u : TemperedPathSpace ↦ weightedSup μ T u.testedValue ^ p) (P i) := by
  let Z (u : TemperedPathSpace) := weightedSup μ T u.testedValue
  have hZ := measurable_temperedWeightedSup hT hμ
  have hZ₀ (u : TemperedPathSpace) : 0 ≤ Z u := by
    let a : TemperedSlab T := (⟨0, ⟨le_rfl, hT⟩⟩, 0)
    refine (show 0 ≤ weight μ (u.testedValue a.1.val) a.2 by unfold weight; positivity).trans ?_
    exact le_ciSup (bddAbove_weightedSlab u T μ hμ) a
  obtain ⟨N, hN⟩ := exists_nat_ge T
  let γ := (1 / 4 - 2 / q) / 2
  have hq₀ : 0 < q := by linarith
  have hpos : 0 < 1 / 4 - 2 / q := sub_pos.mpr ((div_lt_iff₀ hq₀).mpr (by linarith))
  have hγ : 0 < γ := half_pos hpos
  have hγq : γ < 1 / 4 - 2 / q := half_lt_self hpos
  obtain ⟨D, hD, htail⟩ := uniform_horizonEnvelope_bound hq hγ hγq hm N
  let B : ℝ := (1 + rectangleChainingConstant γ) * (1 / μ + 2)
  have hB : 0 < B := by
    dsimp [B]
    have := rectangleChainingConstant_nonneg hγ
    positivity
  refine integrable_positive_rpow_of_tail hZ hZ₀ hp hpq
    (C := D * B ^ q) (by positivity) ?_
  intro r hr
  let A := r / B
  have hA : 0 < A := div_pos hr hB
  have hOn (u : TemperedPathSpace) (hu : u ∈ horizonEnvelope N γ A) : Z u ≤ r := by
    letI : Nonempty (TemperedSlab T) := ⟨(⟨0, ⟨le_rfl, hT⟩⟩, 0)⟩
    apply ciSup_le
    intro a
    have ht : a.1.val ∈ Icc (0 : ℝ) N := ⟨a.1.property.1, a.1.property.2.trans hN⟩
    have he := tilesEnvelope_growth hA.le hγ hu.1 ht a.2
    have hnonneg : 0 ≤ (1 + rectangleChainingConstant γ) * A := by
      have := rectangleChainingConstant_nonneg hγ
      positivity
    calc
      _ ≤ Real.exp (-μ * |a.2|) * ((1 + rectangleChainingConstant γ) * A * (|a.2| + 2)) :=
        mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
      _ ≤ (1 + rectangleChainingConstant γ) * A * (1 / μ + 2) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (exp_weight_mul_linear_le hμ (abs_nonneg _)) hnonneg
      _ = r := by
        calc
          _ = A * B := by dsimp [B]; ring
          _ = r := div_mul_cancel₀ r hB.ne'
  refine (measure_mono (t := (horizonEnvelope N γ A)ᶜ) (fun u hu hmem ↦
    (not_lt_of_ge (hOn u hmem)) hu)).trans ((htail i A hA).trans_eq ?_)
  congr 1
  dsimp [A]
  rw [Real.div_rpow hr.le hB.le, div_div_eq_mul_div, Real.rpow_neg hr.le, div_eq_mul_inv]

/-- Compose the same moment bound with a measurable path-valued field on
its original probability space. -/
theorem integrable_weightedSup_rpow_of_temperedPathLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace TemperedPathSpace] [OpensMeasurableSpace TemperedPathSpace]
    {Z : Ω → TemperedPathSpace} (hZ : Measurable Z)
    {q : ℝ} (hq : 8 < q)
    (hm : ArchivedMarginalRectangleMoments (fun _ : Unit ↦ P.map Z) q)
    {T μ p : ℝ} (hT : 0 ≤ T) (hμ : 0 < μ) (hp : 1 ≤ p) (hpq : p < q) :
    Integrable (fun ω ↦ weightedSup μ T (Z ω).testedValue ^ p) P := by
  letI : IsProbabilityMeasure (P.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have he := integrable_temperedWeightedSup_rpow_of_rectangleMoments hq hm () hT hμ hp hpq
  exact (integrable_map_measure ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).measurable.comp
    (measurable_temperedWeightedSup hT hμ)).aestronglyMeasurable hZ.aemeasurable).mp he

private theorem lintegral_abs_even_le_of_sq_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} {m : ℕ} (hm : 0 < m) {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm f ((2 * m : ℕ) : ℝ≥0∞) P ^ 2 ≤ ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal (|f ω| ^ ((2 * m : ℕ) : ℝ)) ∂P) ≤ ENNReal.ofReal (C ^ m) := by
  have h₂m : 0 < 2 * m := by omega
  have he : (∫⁻ ω, ENNReal.ofReal (|f ω| ^ ((2 * m : ℕ) : ℝ)) ∂P) =
      eLpNorm f ((2 * m : ℕ) : ℝ≥0∞) P ^ (2 * m) := by
    have hpt (ω : Ω) : ENNReal.ofReal (|f ω| ^ ((2 * m : ℕ) : ℝ)) =
        ‖f ω‖ₑ ^ ((2 * m : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs,
        ofReal_norm_eq_enorm, ENNReal.rpow_natCast]
    simp_rw [hpt]
    rw [eLpNorm_eq_eLpNorm' (by exact_mod_cast h₂m.ne') (ENNReal.natCast_ne_top _),
      ENNReal.toReal_natCast, ← ENNReal.rpow_natCast]
    exact lintegral_rpow_enorm_eq_rpow_eLpNorm' (by exact_mod_cast h₂m)
  rw [he, ENNReal.ofReal_pow hC, pow_mul]
  exact pow_le_pow_left' h m

/-- Squared even-order norm bounds with the heat scaling yield the
archived rectangle moments at that order. -/
theorem archivedMarginalRectangleMoments_of_even_norm_bounds {ι : Type*}
    [MeasurableSpace TemperedPathSpace] {P : ι → Measure TemperedPathSpace}
    {m : ℕ} (hm : 0 < m)
    (h : ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) N, ∀ x,
        eLpNorm (fun u ↦ u.testedValue t x) ((2 * m : ℕ) : ℝ≥0∞) (P i) ^ 2 ≤ ENNReal.ofReal K) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) N, ∀ s ∈ Icc (0 : ℝ) N, ∀ x y,
        eLpNorm (fun u ↦ u.testedValue t x - u.testedValue s y) ((2 * m : ℕ) : ℝ≥0∞) (P i) ^ 2 ≤
          ENNReal.ofReal (K * (|x - y| + Real.sqrt |t - s|)))) :
    ArchivedMarginalRectangleMoments P ((2 * m : ℕ) : ℝ) := by
  intro N
  obtain ⟨K, hK, hpoint, hinc⟩ := h N
  refine ⟨K ^ m, by positivity, fun i t ht x ↦
    lintegral_abs_even_le_of_sq_norm hm hK (hpoint i t ht x), ?_⟩
  intro i t ht s hs x y
  let a := |x - y| ^ (1 / 2 : ℝ)
  let b := |t - s| ^ (1 / 4 : ℝ)
  have ha : a ^ 2 = |x - y| := by
    rw [show a = Real.sqrt |x - y| from (Real.sqrt_eq_rpow _).symm, Real.sq_sqrt (abs_nonneg _)]
  have hb : b ^ 2 = Real.sqrt |t - s| := by
    rw [Real.sqrt_eq_rpow]
    dsimp [b]
    rw [← Real.rpow_mul_natCast (abs_nonneg _)]
    norm_num
  have hab : |x - y| + Real.sqrt |t - s| ≤ (a + b) ^ 2 := by
    rw [← ha, ← hb]
    nlinarith [mul_nonneg (show 0 ≤ a from Real.rpow_nonneg (abs_nonneg _) _)
      (show 0 ≤ b from Real.rpow_nonneg (abs_nonneg _) _)]
  have hn := (hinc i t ht s hs x y).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hab hK))
  refine (lintegral_abs_even_le_of_sq_norm hm (by positivity) hn).trans_eq ?_
  congr 1
  change (K * (a + b) ^ 2) ^ m = K ^ m * (a + b) ^ ((2 * m : ℕ) : ℝ)
  rw [Real.rpow_natCast, mul_pow, ← pow_mul]

end SBM
