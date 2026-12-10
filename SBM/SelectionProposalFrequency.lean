import SBM.SelectionLimit
import SBM.SelectionGoodInitialEvent
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace SBM.SelectionProposalFrequency

open SBM.SelectionLimit SBM.SelectionPacking SBM.SelectionGoodInitialEvent SBM.SelectionSourceTruncation

/-- The local mass screen has its plateau on the stronger lower
mass threshold, terminal screen, and all prefix screens. -/
theorem screenCutoff_eq_one {N : ℕ} {m b c₀ C₀ : ℝ} (hm : 0 < m) (hc : 0 < c₀)
    (hC : 0 < C₀) (w : WeightedProfile) (x : ℝ)
    (hT : 2 * c₀ ≤ localMass m w x / m)
    (hB : gaussianAverage b m w x ≤ C₀ / 2)
    (hprefix : ∀ k ≤ N, ∑ j ∈ range (k + 1), gaussianAverage b (dyadicRadius j) w x ≤
      (C₀ / 2) * ((k : ℝ) + 1)) :
    screenCutoff N m b c₀ C₀ w x = 1 := by
  have hclip {r : ℝ} (hr : 1 ≤ r) : clip r = 1 := by
    rw [clip, min_eq_right hr, max_eq_right zero_le_one]
  have hL : 2 ≤ localMass m w x / (c₀ * m) := by
    apply (le_div_iff₀ (mul_pos hc hm)).2
    simpa only [mul_assoc] using (le_div_iff₀ hm).1 hT
  have hG : 2 * gaussianAverage b m w x / C₀ ≤ 1 := by
    apply (div_le_iff₀ hC).2
    linarith
  unfold screenCutoff
  rw [hclip (by linarith only [hL]), hclip (by linarith only [hG]), one_mul, one_mul]
  apply prod_eq_one
  intro k hk
  apply hclip
  have hD : 0 < C₀ * ((k : ℝ) + 1) := by positivity
  have hS : 2 * (∑ j ∈ range (k + 1), gaussianAverage b (dyadicRadius j) w x) /
      (C₀ * ((k : ℝ) + 1)) ≤ 1 := by
    apply (div_le_iff₀ hD).2
    have h := hprefix k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    linarith only [h]
  linarith only [hS]

/-- A finite-measure version of the Cauchy–Schwarz occupation lower
bound, with explicit dependence on the mass upper bound. -/
theorem weighted_occupation_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → ℝ} (hT : Measurable T) (hT₀ : ∀ p, 0 ≤ T p)
    (hT₂ : MemLp T 2 μ) {c M K : ℝ} (hc : 0 < c) (hM : 0 < M) (hK : 0 < K)
    (hmass : μ.real univ ≤ M) (hmean : c ≤ ∫ p, T p ∂μ)
    (hsq : (∫ p, T p ^ 2 ∂μ) ≤ K) :
    (c / 2) ^ 2 / K ≤ μ.real {p | c / (2 * M) ≤ T p} := by
  let A := {p | c / (2 * M) ≤ T p}
  have hA : MeasurableSet A := measurableSet_le measurable_const hT
  have hi := hT₂.integrable one_le_two
  have hsmall : (∫ p in Aᶜ, T p ∂μ) ≤ c / 2 := by
    have hs := setIntegral_mono_on hi.integrableOn
      (integrable_const (c / (2 * M))).integrableOn hA.compl
        (fun p hp => le_of_lt (lt_of_not_ge (show ¬ c / (2 * M) ≤ T p from hp)))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hs
    calc
      _ ≤ c / (2 * M) * μ.real Aᶜ := hs
      _ ≤ c / (2 * M) * M := mul_le_mul_of_nonneg_left
        ((measureReal_mono (subset_univ _)).trans hmass) (by positivity)
      _ = _ := by field_simp
  have hadd := integral_add_compl hA hi
  have hbig : c / 2 ≤ ∫ p in A, T p ∂μ := by linarith
  have hCS := integral_event_le_sqrt_moment hT₂ (ae_of_all _ hT₀) hA
  have hroot := hbig.trans (hCS.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq)
    (Real.sqrt_nonneg _)))
  apply (div_le_iff₀ hK).2
  calc
    _ ≤ (Real.sqrt K * Real.sqrt (μ.real A)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hroot 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt measureReal_nonneg, mul_comm]

/-- Exponential Markov bound under the weighted proposal law. -/
theorem exponential_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {tilt a B : ℝ} (htilt : 0 < tilt)
    (hX : Integrable (fun p => Real.exp (tilt * X p)) μ)
    (hB : (∫ p, Real.exp (tilt * X p) ∂μ) ≤ B) :
    μ.real {p | a < X p} ≤ B * Real.exp (-(tilt * a)) := by
  have hsub : {p | a < X p} ⊆ {p | Real.exp (tilt * a) < Real.exp (tilt * X p)} :=
    fun _ hp => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hp htilt)
  calc
    _ ≤ μ.real {p | Real.exp (tilt * a) < Real.exp (tilt * X p)} := measureReal_mono hsub
    _ ≤ (∫ p, Real.exp (tilt * X p) ∂μ) / Real.exp (tilt * a) :=
      markov_loss hX (ae_of_all _ fun _ => (Real.exp_pos _).le) (Real.exp_pos _)
    _ ≤ _ := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hB (Real.exp_pos _).le

/-- A terminal exponential moment controls the second moment of
the local occupation, via the exact pointwise domination. -/
theorem square_of_exponential_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T B : Ω → ℝ} (hT : Measurable T) (hT₀ : ∀ p, 0 ≤ T p)
    {tilt a E : ℝ} (htilt : 0 < tilt) (ha : 0 ≤ a)
    (hdom : ∀ p, T p ≤ a * B p)
    (hE : Integrable (fun p => Real.exp (tilt * B p)) μ)
    (hbound : (∫ p, Real.exp (tilt * B p) ∂μ) ≤ E) :
    MemLp T 2 μ ∧ (∫ p, T p ^ 2 ∂μ) ≤ (2 * (a / tilt) ^ 2) * E := by
  let K := 2 * (a / tilt) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (p : Ω) : T p ^ 2 ≤ K * Real.exp (tilt * B p) := by
    by_cases ha0 : a = 0
    · have hz : T p = 0 := le_antisymm (by simpa [ha0] using hdom p) (hT₀ p)
      simp [K, ha0, hz]
    have hp : 0 ≤ B p :=
      nonneg_of_mul_nonneg_right ((hT₀ p).trans (hdom p)) (lt_of_le_of_ne ha (Ne.symm ha0))
    have he := Real.pow_div_factorial_le_exp (tilt * B p) (mul_nonneg htilt.le hp) 2
    norm_num [Nat.factorial] at he
    calc
      _ ≤ (a * B p) ^ 2 := pow_le_pow_left₀ (hT₀ p) (hdom p) 2
      _ = K * ((tilt * B p) ^ 2 / 2) := by dsimp [K]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left he hK
  have hi : Integrable (fun p => T p ^ 2) μ := (hE.const_mul K).mono'
    (hT.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint p)
  refine ⟨(memLp_two_iff_integrable_sq hT.aestronglyMeasurable).2 hi, ?_⟩
  refine (integral_mono hi (hE.const_mul K) hpoint).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbound hK

/-- The finite prefix union costs a geometric series, uniformly in
the depth of the dyadic screen. -/
theorem prefix_exponential_loss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (N : ℕ) {B : ℕ → Ω → ℝ} {tilt C D a : ℝ}
    (htilt : 0 < tilt) (hC : 0 ≤ C) (ha : 1 ≤ a)
    (hi : ∀ k ≤ N, Integrable (fun p => Real.exp (tilt * B k p)) μ)
    (hB : ∀ k ≤ N, (∫ p, Real.exp (tilt * B k p) ∂μ) ≤ C * Real.exp (D * (k + 1))) :
    μ.real (⋃ k ∈ range (N + 1), {p | (D + a) / tilt * (k + 1) < B k p}) ≤
      2 * C * Real.exp (-a) := by
  have he (k : ℕ) : Real.exp (-a * (k + 1)) ≤ Real.exp (-a) * (1 / 2 : ℝ) ^ k := by
    rw [show -a * ((k : ℝ) + 1) = -a + (k : ℝ) * (-a) by ring,
      Real.exp_add, Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    calc
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (neg_le_neg ha)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have hx := Real.add_one_le_exp (1 : ℝ)
        rw [one_div]
        exact inv_anti₀ (show 0 < (2 : ℝ) by norm_num) (by linarith)
  calc
    _ ≤ ∑ k ∈ range (N + 1), μ.real {p | (D + a) / tilt * (k + 1) < B k p} :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ range (N + 1), (C * Real.exp (-a)) * (1 / 2 : ℝ) ^ k := by
      apply sum_le_sum
      intro k hk
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      refine (exponential_tail_le htilt (hi k hk') (hB k hk')).trans ?_
      rw [mul_assoc, ← Real.exp_add,
        show D * (↑k + 1) + -(tilt * ((D + a) / tilt * (↑k + 1))) =
          -a * (↑k + 1) by field_simp; ring]
      exact (mul_le_mul_of_nonneg_left (he k) hC).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      have hg := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
      have hsum : ∑ k ∈ range (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
        have h := hg.summable.sum_le_tsum (range (N + 1)) (fun k _ => by positivity)
        rw [hg.tsum_eq] at h
        norm_num at h
        exact h
      exact (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC (Real.exp_pos _).le)).trans_eq (by ring)

/-- For positive decay, the normalized box mass is dominated by the
Gaussian test used at the terminal scale. The input is the existing
Gaussian integrability for the profile. -/
theorem normalizedLocalMass_le_gaussian {m b : ℝ} (hm : 0 < m) (hb : 0 ≤ b)
    (w : WeightedProfile) (x : ℝ)
    (hi : Integrable (fun y => Real.exp (-b * (y - x) ^ 2 / m) * fieldValue w y)) :
    localMass m w x / m ≤ Real.exp b * gaussianAverage b m w x := by
  let A := Icc (x - Real.sqrt m) (x + Real.sqrt m)
  have hmass : IntegrableOn (fieldValue w) A := by
    have hw : Continuous (fun y : ℝ => fieldValue w y) := by
      unfold fieldValue
      exact ((Real.continuous_exp.comp continuous_abs).mul w.continuous).max continuous_const
    exact hw.continuousOn.integrableOn_compact isCompact_Icc
  have hbound (y : ℝ) (hy : y ∈ A) :
      fieldValue w y ≤ Real.exp b * (Real.exp (-b * (y - x) ^ 2 / m) * fieldValue w y) := by
    have hrad : |y - x| ≤ Real.sqrt m := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hrad 2
    rw [sq_abs, Real.sq_sqrt hm.le] at hs
    have he : 0 ≤ b + -b * (y - x) ^ 2 / m := by
      have hh := mul_le_mul_of_nonneg_left hs hb
      have h := (div_le_iff₀ hm).2 hh
      rw [neg_mul, neg_div]
      linarith
    rw [← mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_left (fieldValue_nonneg _ _) (Real.one_le_exp he)
  have h := (setIntegral_mono_on hmass (hi.const_mul (Real.exp b)).integrableOn
      measurableSet_Icc hbound).trans
    (setIntegral_le_integral (hi.const_mul (Real.exp b))
      (ae_of_all _ fun y => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.exp_pos _).le (fieldValue_nonneg w y))))
  rw [integral_const_mul] at h
  rw [localMass, gaussianAverage]
  exact (div_le_div_of_nonneg_right h hm.le).trans_eq (by ring)

/-- The finite-screen calculation gives thresholds independent of
the grid depth and of the law index. The inputs are the weighted
estimates supplied by the mixed and exponential Laplace bounds. -/
theorem uniform_strong_screen_mass {I Ω : Type*} [MeasurableSpace Ω]
    (μ : I → Measure Ω) [∀ i, IsFiniteMeasure (μ i)] (N : I → ℕ)
    (T J B : I → Ω → ℝ) (S : I → ℕ → Ω → ℝ)
    {c M E D tilt a Jmax : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (htilt : 0 < tilt) (ha : 0 ≤ a) (hJmax : 0 ≤ Jmax)
    (hTm : ∀ i, Measurable (T i)) (hT₀ : ∀ i p, 0 ≤ T i p)
    (hdom : ∀ i p, T i p ≤ a * B i p)
    (hJ : ∀ i, Integrable (J i) (μ i)) (hJ₀ : ∀ i p, 0 ≤ J i p)
    (hJi : ∀ i, (∫ p, J i p ∂μ i) ≤ Jmax)
    (hmass : ∀ i, (μ i).real univ ≤ M)
    (hmean : ∀ i, c ≤ ∫ p, T i p ∂μ i)
    (hBi : ∀ i, Integrable (fun p => Real.exp (tilt * B i p)) (μ i))
    (hB : ∀ i, (∫ p, Real.exp (tilt * B i p) ∂μ i) ≤ E)
    (hSi : ∀ i k, k ≤ N i → Integrable (fun p => Real.exp (tilt * S i k p)) (μ i))
    (hS : ∀ i k, k ≤ N i → (∫ p, Real.exp (tilt * S i k p) ∂μ i) ≤
      E * Real.exp (D * (k + 1))) :
    ∃ c₀ C₀ J₀ δ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < J₀ ∧ 0 < δ ∧
      ∀ i, δ ≤ (μ i).real {p | 2 * c₀ ≤ T i p ∧ B i p ≤ C₀ / 2 ∧
        (∀ k ≤ N i, S i k p ≤ (C₀ / 2) * ((k : ℝ) + 1)) ∧ J i p ≤ J₀} := by
  let K := 1 + (2 * (a / tilt) ^ 2) * E
  let d := (c / 2) ^ 2 / K
  let s := 1 + 12 * E / d
  let j := 1 + 4 * Jmax / d
  let c₀ := c / (4 * M)
  let C₀ := 2 * ((D + s) / tilt)
  have hK : 0 < K := by dsimp [K]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hs : 1 ≤ s := by dsimp [s]; exact le_add_of_nonneg_right (by positivity)
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hj : 0 < j := by dsimp [j]; positivity
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hscale : C₀ / 2 = (D + s) / tilt := by dsimp [C₀]; ring
  have hsmall : 2 * c₀ = c / (2 * M) := by dsimp [c₀]; ring
  have hEd : E / s ≤ d / 12 := by
    apply (div_le_iff₀ hs').2
    dsimp [s]
    field_simp
    linarith
  have hJd : Jmax / j ≤ d / 4 := by
    apply (div_le_iff₀ hj).2
    dsimp [j]
    field_simp
    linarith
  have hexp : Real.exp (-s) ≤ 1 / s := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hs' (by linarith only [Real.add_one_le_exp s])
  have hexpE : E * Real.exp (-s) ≤ d / 12 := by
    exact (mul_le_mul_of_nonneg_left hexp hE).trans (by rwa [mul_one_div])
  refine ⟨c₀, C₀, j, d / 2, hc₀, hC₀, hj, by positivity, ?_⟩
  intro i
  let A := {p | 2 * c₀ ≤ T i p}
  let F := {p | C₀ / 2 < B i p}
  let U := ⋃ k ∈ range (N i + 1), {p | (C₀ / 2) * ((k : ℝ) + 1) < S i k p}
  let Z := {p | j < J i p}
  obtain ⟨hTi, hTmom⟩ := square_of_exponential_bound (hTm i) (hT₀ i) htilt ha
    (hdom i) (hBi i) (hB i)
  have hA : d ≤ (μ i).real A := by
    dsimp [d, A]
    rw [hsmall]
    exact weighted_occupation_lower (hTm i) (hT₀ i) hTi hc hM hK (hmass i)
      (hmean i) (hTmom.trans (by dsimp [K]; linarith))
  have hF : (μ i).real F ≤ d / 12 := by
    refine (exponential_tail_le htilt (hBi i) (hB i)).trans ?_
    rw [hscale, show -(tilt * ((D + s) / tilt)) = -(D + s) by field_simp]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hE).trans hexpE
  have hU : (μ i).real U ≤ d / 6 := by
    dsimp [U]
    rw [hscale]
    have h := prefix_exponential_loss (N i) htilt hE hs (hSi i) (hS i)
    exact h.trans (by linarith only [hexpE])
  have hZ : (μ i).real Z ≤ d / 4 := by
    exact (markov_loss (hJ i) (ae_of_all _ (hJ₀ i)) hj).trans
      ((div_le_div_of_nonneg_right (hJi i) hj.le).trans hJd)
  have hbad := (measureReal_union_le (μ := μ i) (F ∪ U) Z).trans
    (add_le_add_right (measureReal_union_le F U) _)
  have hdiff := le_measureReal_diff (μ := μ i) (s₁ := A) (s₂ := (F ∪ U) ∪ Z)
  have hsub : A \ ((F ∪ U) ∪ Z) ⊆ {p | 2 * c₀ ≤ T i p ∧ B i p ≤ C₀ / 2 ∧
      (∀ k ≤ N i, S i k p ≤ (C₀ / 2) * ((k : ℝ) + 1)) ∧ J i p ≤ j} := by
    intro p hp
    have hn : p ∉ (F ∪ U) ∪ Z := hp.2
    refine ⟨hp.1, le_of_not_gt (fun h => hn (Or.inl (Or.inl h))), ?_,
      le_of_not_gt (fun h => hn (Or.inr h))⟩
    intro k hk
    apply le_of_not_gt
    intro h
    exact hn (Or.inl (Or.inr (mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h)))
  exact (show d / 2 ≤ (μ i).real A - (μ i).real ((F ∪ U) ∪ Z) by
    linarith only [hA, hbad, hF, hU, hZ]).trans (hdiff.trans (measureReal_mono hsub))

section ProfileLaw

local notation "proposalVolume" => (volume.restrict (Icc (-1 : ℝ) 1))

variable [MeasurableSpace WeightedProfile] [OpensMeasurableSpace WeightedProfile]

/-- The archive's weighted measure on the field and proposed center. -/
noncomputable def proposalTilt (Q : Measure WeightedProfile) (q ell : ℝ) :
    Measure (WeightedProfile × ℝ) :=
  (Q.prod proposalVolume).withDensity (fun p => ENNReal.ofReal (baseDensity q ell p.1 p.2))

theorem proposalTilt_finite (Q : Measure WeightedProfile) [IsFiniteMeasure Q]
    {q ell : ℝ} (hq : 0 < q) : IsFiniteMeasure (proposalTilt Q q ell) := by
  unfold proposalTilt
  apply isFiniteMeasure_withDensity_ofReal
  refine ((integrable_const (μ := Q.prod proposalVolume) (q ^ (2 * ell) / q)).mono'
    (continuous_baseDensity q ell).aestronglyMeasurable ?_).2
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (baseDensity_bounds hq ell p.1 p.2).1]
    exact (baseDensity_bounds hq ell p.1 p.2).2

/-- The denominator evaluated under the tilted law integrates to
the original law's second moment of the normalizing mass. -/
theorem proposalTilt_integral_normalizer (Q : Measure WeightedProfile) [IsFiniteMeasure Q]
    {q ell : ℝ} (hq : 0 < q) :
    Integrable (fun p => densityNormalizer q ell p.1) (proposalTilt Q q ell) ∧
      (∫ p, densityNormalizer q ell p.1 ∂proposalTilt Q q ell) =
        ∫ w, densityNormalizer q ell w ^ 2 ∂Q := by
  have hD : Measurable (fun p : WeightedProfile × ℝ => baseDensity q ell p.1 p.2) :=
    (continuous_baseDensity q ell).measurable
  have hJ : Measurable (densityNormalizer q ell) := (continuous_densityNormalizer hq ell).measurable
  have hJ₀ (w : WeightedProfile) : 0 ≤ densityNormalizer q ell w :=
    integral_nonneg fun x => (baseDensity_bounds hq ell w x).1
  let cap := q ^ (2 * ell) / q
  have hc : 0 ≤ cap := by dsimp [cap]; positivity
  have hL (w : WeightedProfile) : Integrable (baseDensity q ell w) proposalVolume := by
    refine (integrable_const cap).mono' (hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (baseDensity_bounds hq ell w x).1]
      exact (baseDensity_bounds hq ell w x).2
  have hJcap (w : WeightedProfile) : densityNormalizer q ell w ≤ cap * (proposalVolume).real univ := by
    have hh := integral_mono (hL w) (integrable_const cap)
      (fun x => (baseDensity_bounds hq ell w x).2)
    change densityNormalizer q ell w ≤ _ at hh
    simpa only [integral_const, smul_eq_mul, mul_comm] using hh
  have hi : Integrable (fun p : WeightedProfile × ℝ =>
      baseDensity q ell p.1 p.2 * densityNormalizer q ell p.1) (Q.prod proposalVolume) := by
    refine (integrable_const (cap * (cap * (proposalVolume).real univ))).mono'
      (hD.mul (hJ.comp measurable_fst)).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (baseDensity_bounds hq ell p.1 p.2).1 (hJ₀ p.1))]
      exact mul_le_mul (baseDensity_bounds hq ell p.1 p.2).2 (hJcap p.1) (hJ₀ p.1) hc
  have hconvert : (fun p : WeightedProfile × ℝ =>
      (ENNReal.ofReal (baseDensity q ell p.1 p.2)).toReal • densityNormalizer q ell p.1) =
      fun p => baseDensity q ell p.1 p.2 * densityNormalizer q ell p.1 := by
    ext p
    rw [ENNReal.toReal_ofReal (baseDensity_bounds hq ell _ _).1, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [proposalTilt, integrable_withDensity_iff_integrable_smul₀'
        hD.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hconvert]
    exact hi
  rw [proposalTilt, integral_withDensity_eq_integral_toReal_smul₀ hD.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hconvert, integral_prod _ hi]
  congr 1
  ext w
  change (∫ y, baseDensity q ell w y * densityNormalizer q ell w ∂proposalVolume) = _
  rw [integral_mul_const, pow_two]
  rfl

/-- The proposal probability equals the tilted integral of the
actual screen divided by the archived denominator. -/
theorem integral_oneProposal_eq_tilt (Q : Measure WeightedProfile) [IsFiniteMeasure Q]
    (N : ℕ) {m b q : ℝ} (hm : 0 < m) (hb : 0 < b) (hq : 0 < q) (c₀ C₀ ell : ℝ) :
    (∫ w, (screenedKernel N hm hb hq c₀ C₀ ell).oneProposal w ∂Q) =
      ∫ p, screenCutoff N m b c₀ C₀ p.1 p.2 / (1 + densityNormalizer q ell p.1)
        ∂proposalTilt Q q ell := by
  have hD : Measurable (fun p : WeightedProfile × ℝ => baseDensity q ell p.1 p.2) :=
    (continuous_baseDensity q ell).measurable
  have hi : Integrable (fun p : WeightedProfile × ℝ => proposalDensity N m b c₀ C₀ q ell p.1 p.2)
      (Q.prod proposalVolume) := by
    refine (integrable_const (q ^ (2 * ell) / q)).mono'
      (continuous_proposalDensity N hm hb hq c₀ C₀ ell).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      have hp := (proposalDensity_bounds N hm hb hq c₀ C₀ ell p.1).1 p.2
      change ‖proposalDensity N m b c₀ C₀ q ell p.1 p.2‖ ≤ _
      rw [Real.norm_of_nonneg hp.1]
      exact hp.2
  rw [proposalTilt, integral_withDensity_eq_integral_toReal_smul₀ hD.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (baseDensity_bounds hq ell _ _).1, smul_eq_mul]
  have he : (fun p : WeightedProfile × ℝ => baseDensity q ell p.1 p.2 *
      (screenCutoff N m b c₀ C₀ p.1 p.2 / (1 + densityNormalizer q ell p.1))) =
      fun p => proposalDensity N m b c₀ C₀ q ell p.1 p.2 := by
    ext p
    unfold proposalDensity screenedProposalDensity densityNormalizer
    ring
  rw [he, integral_prod _ hi]
  rfl

/-- Integrate the mixed one-point Laplace lower bound over the box
and the proposal window. The factors from both interval lengths
are retained, so the result is uniform at the dyadic scale. -/
theorem proposalTilt_integral_localMass_lower (Q : Measure WeightedProfile)
    [IsFiniteMeasure Q] {m q ell c : ℝ} (hm : 0 < m) (hq : 0 < q)
    (hbox : ∀ x ∈ Icc (-1 : ℝ) 1,
      Integrable (fun p : WeightedProfile × ℝ =>
        baseDensity q ell p.1 x * fieldValue p.1 p.2)
        (Q.prod (volume.restrict (Icc (x - Real.sqrt m) (x + Real.sqrt m)))))
    (hjoint : Integrable (fun p : WeightedProfile × ℝ =>
      baseDensity q ell p.1 p.2 * (localMass m p.1 p.2 / m)) (Q.prod proposalVolume))
    (hmixed : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (x - Real.sqrt m) (x + Real.sqrt m),
      c * Real.sqrt m ≤ ∫ w, baseDensity q ell w x * fieldValue w y ∂Q) :
    4 * c ≤ ∫ p, localMass m p.1 p.2 / m ∂proposalTilt Q q ell := by
  have hL := (continuous_baseDensity q ell).measurable
  have hsection (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      (2 : ℝ) * c ≤ ∫ w, baseDensity q ell w x * (localMass m w x / m) ∂Q := by
    let V := Icc (x - Real.sqrt m) (x + Real.sqrt m)
    let f : WeightedProfile × ℝ → ℝ := fun p => baseDensity q ell p.1 x * fieldValue p.1 p.2
    have hi := hbox x hx
    have he (w : WeightedProfile) : baseDensity q ell w x * (localMass m w x / m) =
        (∫ y in V, f (w, y)) / m := by
      simp only [f, integral_const_mul, V, localMass, mul_div_assoc]
    simp_rw [he, integral_div]
    rw [integral_integral_swap hi]
    have hbound : (∫ _y in V, c * Real.sqrt m) ≤ ∫ y in V, ∫ w, f (w, y) ∂Q :=
      setIntegral_mono_on (integrable_const (μ := volume.restrict V) _) hi.integral_prod_right
        measurableSet_Icc (hmixed x hx)
    have hconst : (∫ _y in V, c * Real.sqrt m) = 2 * c * m := by
      dsimp only [V]
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg m])]
      calc
        _ = 2 * c * (Real.sqrt m) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hm.le]
    rw [hconst] at hbound
    exact (le_div_iff₀ hm).2 hbound
  rw [proposalTilt, integral_withDensity_eq_integral_toReal_smul₀ hL.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (baseDensity_bounds hq ell _ _).1, smul_eq_mul]
  rw [integral_prod_symm _ hjoint]
  calc
    _ = ∫ _x in Icc (-1 : ℝ) 1, (2 * c) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc]
      norm_num
      ring
    _ ≤ _ := setIntegral_mono_on (integrable_const (μ := proposalVolume) _)
      hjoint.integral_prod_right measurableSet_Icc hsection

set_option maxHeartbeats 600000 in
/-- The archived one-time proposal margin from its weighted moment
inputs. All screen thresholds, as well as the final strictly positive
probability, are uniform over the supplied grid times and scales. -/
theorem uniform_oneProposal_lower {I : Type*} (Q : I → Measure WeightedProfile)
    [∀ i, IsFiniteMeasure (Q i)] (N : I → ℕ) (m q : I → ℝ) (hmi : ∀ i, 0 < m i)
    (hqi : ∀ i, 0 < q i) {b ell tilt c M E D Jmax : ℝ}
    (hb : 0 < b) (htilt : 0 < tilt) (hc : 0 < c) (hM : 0 < M) (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hJmax : 0 ≤ Jmax)
    (hGaussian : ∀ i w x, Integrable (fun y =>
      Real.exp (-b * (y - x) ^ 2 / m i) * fieldValue w y))
    (hmass : ∀ i, (proposalTilt (Q i) (q i) ell).real univ ≤ M)
    (hmean : ∀ i, c ≤ ∫ p, localMass (m i) p.1 p.2 / m i ∂proposalTilt (Q i) (q i) ell)
    (hJ : ∀ i, (∫ w, densityNormalizer (q i) ell w ^ 2 ∂Q i) ≤ Jmax)
    (hBi : ∀ i, Integrable (fun p => Real.exp (tilt * gaussianAverage b (m i) p.1 p.2))
      (proposalTilt (Q i) (q i) ell))
    (hB : ∀ i, (∫ p, Real.exp (tilt * gaussianAverage b (m i) p.1 p.2)
      ∂proposalTilt (Q i) (q i) ell) ≤ E)
    (hSi : ∀ i k, k ≤ N i → Integrable (fun p => Real.exp (tilt *
      (∑ j ∈ range (k + 1), gaussianAverage b (dyadicRadius j) p.1 p.2)))
      (proposalTilt (Q i) (q i) ell))
    (hS : ∀ i k, k ≤ N i → (∫ p, Real.exp (tilt *
      (∑ j ∈ range (k + 1), gaussianAverage b (dyadicRadius j) p.1 p.2))
      ∂proposalTilt (Q i) (q i) ell) ≤ E * Real.exp (D * (k + 1))) :
    ∃ c₀ C₀ p₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < p₀ ∧
      ∀ i, p₀ ≤ ∫ w, (screenedKernel (N i) (hmi i) hb (hqi i) c₀ C₀ ell).oneProposal w ∂Q i := by
  let μ i := proposalTilt (Q i) (q i) ell
  letI : ∀ i, IsFiniteMeasure (μ i) := fun i => proposalTilt_finite (Q i) (hqi i)
  let T := fun i (p : WeightedProfile × ℝ) => localMass (m i) p.1 p.2 / m i
  let J := fun i (p : WeightedProfile × ℝ) => densityNormalizer (q i) ell p.1
  let B := fun i (p : WeightedProfile × ℝ) => gaussianAverage b (m i) p.1 p.2
  let S := fun (_i : I) (k : ℕ) (p : WeightedProfile × ℝ) =>
    ∑ j ∈ range (k + 1), gaussianAverage b (dyadicRadius j) p.1 p.2
  have hJ₀ (i : I) (p : WeightedProfile × ℝ) : 0 ≤ J i p :=
    integral_nonneg fun x => (baseDensity_bounds (hqi i) ell p.1 x).1
  have hJexact (i : I) := proposalTilt_integral_normalizer (Q i) (ell := ell) (hqi i)
  obtain ⟨c₀, C₀, J₀, δ, hc₀, hC₀, hJ₀', hδ, hgood⟩ :=
    uniform_strong_screen_mass μ N T J B S hc hM hE hD htilt (Real.exp_pos b).le hJmax
      (fun i => (continuous_localMass (m i)).measurable.div_const _)
      (fun i p => div_nonneg (integral_nonneg (fieldValue_nonneg p.1)) (hmi i).le)
      (fun i p => normalizedLocalMass_le_gaussian (hmi i) hb.le p.1 p.2
        (hGaussian i p.1 p.2))
      (fun i => (hJexact i).1) hJ₀ (fun i => (hJexact i).2.trans_le (hJ i))
      hmass hmean hBi hB hSi hS
  refine ⟨c₀, C₀, δ / (1 + J₀), hc₀, hC₀, by positivity, ?_⟩
  intro i
  rw [integral_oneProposal_eq_tilt]
  let A := {p : WeightedProfile × ℝ | 2 * c₀ ≤ T i p ∧ B i p ≤ C₀ / 2 ∧
        (∀ k ≤ N i, S i k p ≤ (C₀ / 2) * ((k : ℝ) + 1)) ∧ J i p ≤ J₀}
  let F := fun p : WeightedProfile × ℝ => screenCutoff (N i) (m i) b c₀ C₀ p.1 p.2 / (1 + J i p)
  have hTm : Measurable (T i) := (continuous_localMass (m i)).measurable.div_const _
  have hBm : Measurable (B i) := (continuous_gaussianAverage hb (hmi i)).measurable
  have hSm (k : ℕ) : Measurable (S i k) := by
    apply Finset.measurable_fun_sum
    intro j _
    exact (continuous_gaussianAverage hb (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).measurable
  have hJm : Measurable (J i) := (continuous_densityNormalizer (hqi i) ell).measurable.comp measurable_fst
  have hA : MeasurableSet A := by
    rw [show A = ({p | 2 * c₀ ≤ T i p} ∩
      ({p | B i p ≤ C₀ / 2} ∩ ((⋂ k : ℕ, ⋂ _ : k ≤ N i,
        {p | S i k p ≤ (C₀ / 2) * ((k : ℝ) + 1)}) ∩ {p | J i p ≤ J₀}))) by
          ext p
          simp only [A, mem_setOf_eq, mem_inter_iff, mem_iInter]]
    exact (measurableSet_le measurable_const hTm).inter
      ((measurableSet_le hBm measurable_const).inter
        ((MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
          measurableSet_le (hSm k) measurable_const).inter (measurableSet_le hJm measurable_const)))
  have hF₀ (p : WeightedProfile × ℝ) : 0 ≤ F p := by
    exact div_nonneg (screenCutoff_bounds (N i) (m i) b c₀ C₀ p.1 p.2).1
      (by linarith [hJ₀ i p])
  have hFm : Measurable F :=
    (continuous_screenCutoff (N i) (hmi i) hb c₀ C₀).measurable.div (measurable_const.add hJm)
  have hFi : Integrable F (μ i) := (integrable_const (1 : ℝ)).mono' hFm.aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (hF₀ p)]
      apply (div_le_one (by linarith [hJ₀ i p])).2
      linarith [(screenCutoff_bounds (N i) (m i) b c₀ C₀ p.1 p.2).2, hJ₀ i p])
  have hlow (p : WeightedProfile × ℝ) (hp : p ∈ A) : 1 / (1 + J₀) ≤ F p := by
    have he := screenCutoff_eq_one (hmi i) hc₀ hC₀ p.1 p.2 hp.1 hp.2.1 hp.2.2.1
    dsimp [F]
    rw [he]
    exact div_le_div_of_nonneg_left zero_le_one (by linarith [hJ₀ i p])
      (add_le_add_left hp.2.2.2 1)
  change δ / (1 + J₀) ≤ ∫ p, F p ∂μ i
  calc
    _ ≤ (μ i).real A / (1 + J₀) :=
      div_le_div_of_nonneg_right (hgood i) (by positivity)
    _ = ∫ _p in A, (1 / (1 + J₀)) ∂μ i := by rw [setIntegral_const, smul_eq_mul]; ring
    _ ≤ ∫ p in A, F p ∂μ i :=
      setIntegral_mono_on (integrable_const _).integrableOn hFi.integrableOn hA hlow
    _ ≤ _ := setIntegral_le_integral hFi (ae_of_all _ hF₀)

end ProfileLaw

end SBM.SelectionProposalFrequency
