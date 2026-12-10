import SBM.RegularizedConvolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter Function MeasureTheory Set
open scoped Topology

namespace SBM.SelectionWalshKernelStability

open SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A deterministic spatial kernel row at each terminal time and point. -/
abbrev KernelRows (T : ℝ) := Icc (0 : ℝ) T → ℝ → SpaceTime → ℝ

/-- Mild evaluations with the initial and external forcing terms separated.
The Walsh representatives of both equations can use exactly the same noise. -/
structure KernelMild (W : WhiteNoise F) (η : ℝ) {T : ℝ}
    (u : Field Ω) (k : KernelRows T) where
  initial : Field Ω
  forcing : Field Ω
  noise : Icc (0 : ℝ) T → ℝ → PredictableL2 F
  noise_val : ∀ t x, (noise t x).val =ᵐ[noiseProductMeasure P]
    fun z => k t x z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2)
  mild : ∀ (t : Icc (0 : ℝ) T) x, ∀ᵐ ω ∂P, u ω t x = initial ω t x + forcing ω t x +
    W.walshIntegral.integral (noise t x) ω

/-- Deterministic exponential time-weighted squared row. -/
noncomputable def weightedRow (a t : ℝ) (k : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  Real.exp (a * (z.1 - t)) * k z ^ 2

/-- Mean square of a sample function at a fixed terminal time with an
exponential weight. -/
noncomputable def weightedMeanSquare (P : Measure Ω) (a t : ℝ) (f : Ω → ℝ) : ℝ :=
  Real.exp (-a * t) * ∫ ω, f ω ^ 2 ∂P

omit [IsProbabilityMeasure P] in
private theorem weightedMeanSquare_nonneg (a t : ℝ) (f : Ω → ℝ) :
    0 ≤ weightedMeanSquare P a t f :=
  mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => sq_nonneg _)

/-- Fubini with a deterministic nonnegative row and a mean-square
envelope on its support. This also proves the needed product integrability. -/
private theorem row_mul_integrable_le {r : SpaceTime → ℝ} {u : Ω × SpaceTime → ℝ}
    (hrm : Measurable r) (hri : Integrable r intensity) (hr : ∀ p, 0 ≤ r p)
    (hum : Measurable u) (hu : ∀ z, 0 ≤ u z)
    {B : ℝ} (hi : ∀ p, r p ≠ 0 → Integrable (fun ω => u (ω, p)) P)
    (hb : ∀ p, r p ≠ 0 → (∫ ω, u (ω, p) ∂P) ≤ B) :
    Integrable (fun z => r z.2 * u z) (noiseProductMeasure P) ∧
      (∫ z, r z.2 * u z ∂noiseProductMeasure P) ≤ B * ∫ p, r p ∂intensity := by
  let G (z : Ω × SpaceTime) := r z.2 * u z
  let c (p : SpaceTime) := ∫ ω, G (ω, p) ∂P
  have hG : Measurable G := (hrm.comp measurable_snd).mul hum
  have hG₀ (z : Ω × SpaceTime) : 0 ≤ G z := mul_nonneg (hr z.2) (hu z)
  have hi' (p : SpaceTime) : Integrable (fun ω => G (ω, p)) P := by
    by_cases hn : r p = 0
    · simp [G, hn]
    · exact (hi p hn).const_mul (r p)
  have hc (p : SpaceTime) : c p ≤ B * r p := by
    have he : c p = r p * (∫ ω, u (ω, p) ∂P) :=
      integral_const_mul (r p) (fun ω => u (ω, p))
    rw [he, mul_comm B]
    by_cases hn : r p = 0
    · simp [hn]
    · exact mul_le_mul_of_nonneg_left (hb p hn) (hr p)
  have hci : Integrable c intensity := by
    apply (hri.const_mul B).mono' hG.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    exact ae_of_all _ fun p =>
      (Real.norm_of_nonneg (integral_nonneg fun ω => hG₀ (ω, p))).trans_le (hc p)
  have hiG : Integrable G (P.prod intensity) := by
    apply (integrable_prod_iff' hG.aestronglyMeasurable).2
    refine ⟨ae_of_all _ hi', ?_⟩
    simpa only [Real.norm_of_nonneg (hG₀ _)] using hci
  refine ⟨hiG, ?_⟩
  change (∫ z, G z ∂P.prod intensity) ≤ _
  rw [integral_prod_symm _ hiG, ← integral_const_mul]
  exact integral_mono hci (hri.const_mul B) hc

private theorem integral_sq_walsh_difference (W : WhiteNoise F) (g h : PredictableL2 F) :
    (∫ ω, (W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ^ 2 ∂P) =
      ∫ z, (g.val z - h.val z) ^ 2 ∂noiseProductMeasure P := by
  let D : PredictableL2 F :=
    ⟨fun z => g.val z - h.val z, g.predictable.sub h.predictable,
      g.squareIntegrable.sub h.squareIntegrable⟩
  have hD : W.walshIntegral.integral D =
      W.walshIntegral.integral g - W.walshIntegral.integral h := by
    simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using W.walshIntegral.linear 1 (-1) g h D
      (ae_of_all _ fun z => by simp [D, sub_eq_add_neg])
  rw [← W.integral_sq_walshIntegral D]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (W.walshIntegral.integral g) (W.walshIntegral.integral h)] with ω hω
  rw [hD, hω]
  rfl

private theorem coeff_diff_sq_le {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    (regularizedCoeff η x - regularizedCoeff η y) ^ 2 ≤
      (2 * Real.sqrt η)⁻¹ ^ 2 * (x - y) ^ 2 := by
  have hc := abs_regularizedCoeff_sub_le hη x y
  have h := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs, div_pow, div_eq_mul_inv, ← inv_pow, mul_comm, sq_abs] at h
  exact h

/-- One row of the two-kernel comparison. The nonlinear term is estimated
using the approximating kernel. The difference of deterministic rows is
tested against the reference field only. -/
theorem weighted_walsh_row_stability (W : WhiteNoise F) {η : ℝ} (hη : 0 < η)
    {a t : ℝ} (u v : Field Ω) (k p : SpaceTime → ℝ) (g h : PredictableL2 F)
    (hkm : Measurable k) (hpm : Measurable p)
    (hΔ : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2))
    (hv : Measurable (fun z : Ω × SpaceTime => regularizedCoeff η (v z.1 z.2.1 z.2.2)))
    (hki : Integrable (weightedRow a t k) intensity)
    (hpi : Integrable (fun z => (k z - p z) ^ 2) intensity)
    (hg : g.val =ᵐ[noiseProductMeasure P] fun z => k z.2 * regularizedCoeff η (u z.1 z.2.1 z.2.2))
    (hh : h.val =ᵐ[noiseProductMeasure P] fun z => p z.2 * regularizedCoeff η (v z.1 z.2.1 z.2.2))
    {M B : ℝ}
    (hgap : ∀ z, k z ≠ 0 → Integrable (fun ω => (u ω z.1 z.2 - v ω z.1 z.2) ^ 2) P ∧
      weightedMeanSquare P a z.1 (fun ω => u ω z.1 z.2 - v ω z.1 z.2) ≤ M)
    (href : ∀ z, k z - p z ≠ 0 →
      Integrable (fun ω => regularizedCoeff η (v ω z.1 z.2) ^ 2) P ∧
        (∫ ω, regularizedCoeff η (v ω z.1 z.2) ^ 2 ∂P) ≤ B) :
    weightedMeanSquare P a t
      (fun ω => W.walshIntegral.integral g ω - W.walshIntegral.integral h ω) ≤
      2 * (2 * Real.sqrt η)⁻¹ ^ 2 * (M * ∫ z, weightedRow a t k z ∂intensity) +
        2 * (B * (Real.exp (-a * t) * ∫ z, (k z - p z) ^ 2 ∂intensity)) := by
  let r := weightedRow a t k
  let s (z : SpaceTime) := Real.exp (-a * t) * (k z - p z) ^ 2
  let A (z : Ω × SpaceTime) :=
    Real.exp (-a * z.2.1) * (u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2) ^ 2
  let C (z : Ω × SpaceTime) := regularizedCoeff η (v z.1 z.2.1 z.2.2) ^ 2
  let L := (2 * Real.sqrt η)⁻¹ ^ 2
  have hrm : Measurable r :=
    ((measurable_fst.sub_const t).const_mul a).exp.mul (hkm.pow_const 2)
  have hsm : Measurable s := ((hkm.sub hpm).pow_const 2).const_mul _
  have hAm : Measurable A := (measurable_fst.comp measurable_snd).const_mul (-a)
    |>.exp |>.mul (hΔ.pow_const 2)
  have ha (z : SpaceTime) (hz : r z ≠ 0) : k z ≠ 0 := by
    intro he; exact hz (by simp [r, weightedRow, he])
  have hc (z : SpaceTime) (hz : s z ≠ 0) : k z - p z ≠ 0 := by
    intro he; exact hz (by simp [s, he])
  have hAR := row_mul_integrable_le hrm hki (fun _ => by dsimp [r, weightedRow]; positivity)
    hAm (fun _ => by dsimp [A]; positivity)
    (fun z hz => ((hgap z (ha z hz)).1).const_mul (Real.exp (-a * z.1)))
    (fun z hz => by dsimp only [A]; rw [integral_const_mul]; exact (hgap z (ha z hz)).2)
  have hCS := row_mul_integrable_le hsm (hpi.const_mul _)
    (fun _ => by dsimp [s]; positivity) (hv.pow_const 2) (fun _ => sq_nonneg _)
    (fun z hz => (href z (hc z hz)).1) (fun z hz => (href z (hc z hz)).2)
  have he (z : Ω × SpaceTime) :
      r z.2 * A z = Real.exp (-a * t) * (k z.2 ^ 2 *
        (u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2) ^ 2) := by
    dsimp [r, weightedRow, A]
    rw [show a * (z.2.1 - t) = -a * t + a * z.2.1 by ring, Real.exp_add]
    rw [show Real.exp (-a * t) * Real.exp (a * z.2.1) * k z.2 ^ 2 *
        (Real.exp (-a * z.2.1) * (u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2) ^ 2) =
      Real.exp (-a * t) * (Real.exp (a * z.2.1) * Real.exp (-a * z.2.1)) *
        (k z.2 ^ 2 * (u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2) ^ 2) by ring]
    rw [neg_mul a z.2.1, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hdiff : Integrable (fun z => Real.exp (-a * t) * (g.val z - h.val z) ^ 2)
      (noiseProductMeasure P) :=
    ((g.squareIntegrable.sub h.squareIntegrable).integrable_sq).const_mul _
  have hbound : (∫ z, Real.exp (-a * t) * (g.val z - h.val z) ^ 2 ∂noiseProductMeasure P) ≤
      ∫ z, (2 * L) * (r z.2 * A z) + 2 * (s z.2 * C z) ∂noiseProductMeasure P := by
    apply integral_mono_ae hdiff ((hAR.1.const_mul _).add (hCS.1.const_mul _))
    filter_upwards [hg, hh] with z hz hw
    let U := regularizedCoeff η (u z.1 z.2.1 z.2.2)
    let V := regularizedCoeff η (v z.1 z.2.1 z.2.2)
    have hx : g.val z - h.val z = k z.2 * (U - V) + (k z.2 - p z.2) * V := by
      rw [hz, hw]; dsimp [U, V]; ring
    change Real.exp (-a * t) * (g.val z - h.val z) ^ 2 ≤
      (2 * L) * (r z.2 * A z) + 2 * (s z.2 * C z)
    rw [hx, he]
    have hsq := coeff_diff_sq_le hη (u z.1 z.2.1 z.2.2) (v z.1 z.2.1 z.2.2)
    have hL := mul_le_mul_of_nonneg_left hsq (sq_nonneg (k z.2))
    have hsum : (k z.2 * (U - V) + (k z.2 - p z.2) * V) ^ 2 ≤
        2 * ((k z.2 * (U - V)) ^ 2 + ((k z.2 - p z.2) * V) ^ 2) := by
      nlinarith only [sq_nonneg (k z.2 * (U - V) - (k z.2 - p z.2) * V)]
    refine (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans ?_
    calc
      _ ≤ Real.exp (-a * t) * (2 * (k z.2 ^ 2 * (L *
            (u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2) ^ 2) + (k z.2 - p z.2) ^ 2 * V ^ 2)) := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add_right hL _) (by norm_num))
          (Real.exp_pos _).le
      _ = _ := by dsimp [s, C, V]; ring
  unfold weightedMeanSquare
  rw [integral_sq_walsh_difference, ← integral_const_mul]
  refine hbound.trans ?_
  rw [integral_add (hAR.1.const_mul _) (hCS.1.const_mul _), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hAR.2 (by dsimp [L]; positivity))
    (mul_le_mul_of_nonneg_left (by simpa only [s, integral_const_mul] using hCS.2) (by norm_num))

/-- Verifiable inputs for same-noise mild stability. The finite weighted
moment cap may depend on the pair. It is used only to make its supremum
finite. The error budgets concern the deterministic kernel rows and the
two inhomogeneous terms, not the difference of the solutions. -/
structure ComparisonInputs {W : WhiteNoise F} {η T : ℝ}
    {u v : Field Ω} {k p : KernelRows T} (U : KernelMild W η u k) (V : KernelMild W η v p)
    (a ρ εK εI εS B : ℝ) : Prop where
  row_meas : ∀ t x, Measurable (k t x) ∧ Measurable (p t x)
  support : ∀ (t : Icc (0 : ℝ) T) x z, z.1 ∉ Icc (0 : ℝ) (t : ℝ) → k t x z = 0 ∧ p t x z = 0
  row_bound : ∀ (t : Icc (0 : ℝ) T) x, Integrable (weightedRow a t (k t x)) intensity ∧
    (∫ z, weightedRow a t (k t x) z ∂intensity) ≤ ρ
  row_error : ∀ (t : Icc (0 : ℝ) T) x, Integrable (fun z => (k t x z - p t x z) ^ 2) intensity ∧
    (∫ z, (k t x z - p t x z) ^ 2 ∂intensity) ≤ εK
  gap_meas : Measurable (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2 - v z.1 z.2.1 z.2.2)
  reference_meas : Measurable (fun z : Ω × SpaceTime => regularizedCoeff η (v z.1 z.2.1 z.2.2))
  gap_integrable : ∀ (t : Icc (0 : ℝ) T) x, Integrable (fun ω => (u ω t x - v ω t x) ^ 2) P
  moment_cap : ∃ M : ℝ, ∀ (t : Icc (0 : ℝ) T) x,
    weightedMeanSquare P a t (fun ω => u ω t x - v ω t x) ≤ M
  reference_bound : ∀ (t : Icc (0 : ℝ) T) x,
    Integrable (fun ω => regularizedCoeff η (v ω t x) ^ 2) P ∧
      (∫ ω, regularizedCoeff η (v ω t x) ^ 2 ∂P) ≤ B
  initial_error : ∀ (t : Icc (0 : ℝ) T) x,
    Integrable (fun ω => (U.initial ω t x - V.initial ω t x) ^ 2) P ∧
      weightedMeanSquare P a t (fun ω => U.initial ω t x - V.initial ω t x) ≤ εI
  forcing_error : ∀ (t : Icc (0 : ℝ) T) x,
    Integrable (fun ω => (U.forcing ω t x - V.forcing ω t x) ^ 2) P ∧
      weightedMeanSquare P a t (fun ω => U.forcing ω t x - V.forcing ω t x) ≤ εS

/-- Weighted Volterra absorption yields a uniform same-noise mean-square
stability estimate. The approximate rows need only a common contraction
bound and a squared distance to the reference rows. -/
theorem weighted_meanSquare_le_of_kernel_errors {W : WhiteNoise F} {η T : ℝ}
    (hη : 0 < η) (hT : 0 ≤ T) {u v : Field Ω} {k p : KernelRows T}
    (U : KernelMild W η u k) (V : KernelMild W η v p)
    {a ρ εK εI εS B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hεK : 0 ≤ εK)
    (hρ : 6 * (2 * Real.sqrt η)⁻¹ ^ 2 * ρ < 1)
    (H : ComparisonInputs U V a ρ εK εI εS B) :
    ∀ (t : Icc (0 : ℝ) T) x,
      weightedMeanSquare P a t (fun ω => u ω t x - v ω t x) ≤
        (3 * (εI + εS) + 6 * B * εK) / (1 - 6 * (2 * Real.sqrt η)⁻¹ ^ 2 * ρ) := by
  let D (z : Icc (0 : ℝ) T × ℝ) := weightedMeanSquare P a z.1 (fun ω => u ω z.1 z.2 - v ω z.1 z.2)
  let M := sSup (range D)
  let L := (2 * Real.sqrt η)⁻¹ ^ 2
  have hL : 0 ≤ L := sq_nonneg _
  have hC : BddAbove (range D) := by
    obtain ⟨C, hC⟩ := H.moment_cap
    exact ⟨C, by rintro _ ⟨⟨t, x⟩, rfl⟩; exact hC t x⟩
  have hM (t : Icc (0 : ℝ) T) (x : ℝ) : D (t, x) ≤ M :=
    le_csSup hC (mem_range_self (t, x))
  have hnon : (range D).Nonempty := ⟨D (⟨0, le_rfl, hT⟩, 0), mem_range_self _⟩
  have hM₀ : 0 ≤ M := (weightedMeanSquare_nonneg _ _ _).trans (hM ⟨0, le_rfl, hT⟩ 0)
  have hmax : M ≤ 3 * (εI + εS) + 6 * B * εK + (6 * L * ρ) * M := by
    apply csSup_le hnon
    rintro _ ⟨⟨t, x⟩, rfl⟩
    let A (ω : Ω) := U.initial ω t x - V.initial ω t x
    let C (ω : Ω) := U.forcing ω t x - V.forcing ω t x
    let N (ω : Ω) := W.walshIntegral.integral (U.noise t x) ω -
      W.walshIntegral.integral (V.noise t x) ω
    have hN : weightedMeanSquare P a t N ≤ 2 * L * (M * ρ) + 2 * (B * εK) := by
      have he := weighted_walsh_row_stability W hη (a := a) (t := (t : ℝ)) u v (k t x) (p t x)
        (U.noise t x) (V.noise t x) (H.row_meas t x).1 (H.row_meas t x).2 H.gap_meas
        H.reference_meas (H.row_bound t x).1 (H.row_error t x).1
        (U.noise_val t x) (V.noise_val t x) (M := M) (B := B)
        (fun z hz => by
          have hz' : z.1 ∈ Icc (0 : ℝ) (t : ℝ) := by
            by_contra hn
            exact hz (H.support t x z hn).1
          exact ⟨H.gap_integrable ⟨z.1, hz'.1, hz'.2.trans t.property.2⟩ z.2,
            hM ⟨z.1, hz'.1, hz'.2.trans t.property.2⟩ z.2⟩)
        (fun z hz => by
          have hz' : z.1 ∈ Icc (0 : ℝ) (t : ℝ) := by
            by_contra hn
            exact hz (by simp [(H.support t x z hn).1, (H.support t x z hn).2])
          exact H.reference_bound ⟨z.1, hz'.1, hz'.2.trans t.property.2⟩ z.2)
      apply he.trans
      have hexp : Real.exp (-a * (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) t.property.1)
      have hkerr : Real.exp (-a * (t : ℝ)) * (∫ z, (k t x z - p t x z) ^ 2 ∂intensity) ≤ εK := by
        calc
          _ ≤ Real.exp (-a * (t : ℝ)) * εK :=
            mul_le_mul_of_nonneg_left (H.row_error t x).2 (Real.exp_pos _).le
          _ ≤ 1 * εK := mul_le_mul_of_nonneg_right hexp hεK
          _ = _ := one_mul _
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.row_bound t x).2 hM₀) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkerr hB) (by norm_num))
    have hiA := (H.initial_error t x).1
    have hiC := (H.forcing_error t x).1
    have hiN : Integrable (fun ω => N ω ^ 2) P :=
      ((Lp.memLp (W.walshIntegral.integral (U.noise t x))).sub
        (Lp.memLp (W.walshIntegral.integral (V.noise t x)))).integrable_sq
    have hsum : D (t, x) ≤ 3 * (weightedMeanSquare P a t A +
        weightedMeanSquare P a t C + weightedMeanSquare P a t N) := by
      have hi := integral_mono_ae (H.gap_integrable t x)
        (((hiA.add hiC).add hiN).const_mul (3 : ℝ)) (by
          filter_upwards [U.mild t x, V.mild t x] with ω hu hv
          have hgap : u ω t x - v ω t x = A ω + C ω + N ω := by
            dsimp [A, C, N]; linarith only [hu, hv]
          change (u ω t x - v ω t x) ^ 2 ≤ 3 * (A ω ^ 2 + C ω ^ 2 + N ω ^ 2)
          rw [hgap]
          nlinarith only [sq_nonneg (A ω - C ω), sq_nonneg (C ω - N ω), sq_nonneg (A ω - N ω)])
      have hsplit := integral_add (hiA.add hiC) hiN
      simp only [Pi.add_apply] at hsplit
      rw [integral_const_mul] at hi
      simp only [Pi.add_apply] at hi
      rw [hsplit, integral_add hiA hiC] at hi
      exact (mul_le_mul_of_nonneg_left hi (Real.exp_pos (-a * (t : ℝ))).le).trans_eq
        (by dsimp [D, weightedMeanSquare]; ring)
    have h := hsum.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (H.initial_error t x).2 (H.forcing_error t x).2) hN) (by norm_num))
    exact h.trans_eq (by ring)
  intro t x
  have hd : 0 < 1 - 6 * L * ρ := sub_pos.mpr hρ
  refine (hM t x).trans ((le_div_iff₀ hd).2 ?_)
  change M * (1 - 6 * L * ρ) ≤ _
  linarith only [hmax]

/-- The stable estimates transfer vanishing deterministic row and inhomogeneous
errors to pointwise mean-square convergence on the common noise space. -/
theorem convergence_of_kernel_errors {W : WhiteNoise F} {η T : ℝ}
    (hη : 0 < η) (hT : 0 ≤ T)
    {v : Field Ω} {p : KernelRows T} (V : KernelMild W η v p)
    {u : ℕ → Field Ω} {k : ℕ → KernelRows T} (U : ∀ n, KernelMild W η (u n) (k n))
    {a ρ B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hρ : 6 * (2 * Real.sqrt η)⁻¹ ^ 2 * ρ < 1)
    {εK εI εS : ℕ → ℝ} (hεK : ∀ n, 0 ≤ εK n)
    (hK : Tendsto εK atTop (𝓝 0)) (hI : Tendsto εI atTop (𝓝 0)) (hS : Tendsto εS atTop (𝓝 0))
    (H : ∀ n, ComparisonInputs (U n) V a ρ (εK n) (εI n) (εS n) B)
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    Tendsto (fun n => ∫ ω, (u n ω t x - v ω t x) ^ 2 ∂P) atTop (𝓝 0) ∧
      TendstoInMeasure P (fun n ω => u n ω t x) atTop (fun ω => v ω t x) := by
  let C : ℝ := 1 - 6 * (2 * Real.sqrt η)⁻¹ ^ 2 * ρ
  have hup : Tendsto (fun n => (3 * (εI n + εS n) + 6 * B * εK n) / C) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_div] using
      (((hI.add hS).const_mul (3 : ℝ)).add (hK.const_mul (6 * B))).div_const C
  have hv := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => weightedMeanSquare_nonneg a t (fun ω => u n ω t x - v ω t x))
    (fun n => weighted_meanSquare_le_of_kernel_errors hη hT (U n) V ha hB (hεK n) hρ (H n) t x)
  have hsq : Tendsto (fun n => ∫ ω, (u n ω t x - v ω t x) ^ 2 ∂P) atTop (𝓝 0) := by
    simpa only [weightedMeanSquare, mul_zero, ← mul_assoc, neg_mul a, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul] using hv.const_mul (Real.exp (a * (t : ℝ)))
  let Z (n : ℕ) (ω : Ω) := u n ω t x - v ω t x
  have hZ (n : ℕ) : MemLp (Z n) 2 P := by
    have hm := (H n).gap_meas.comp
      (measurable_id.prodMk (measurable_const (a := ((t : ℝ), x))))
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ((H n).gap_integrable t x)
  have hnorm (n : ℕ) : eLpNorm (Z n) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ ω, Z n ω ^ 2 ∂P)) := by
    rw [(hZ n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    norm_num [Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have htend : Tendsto (fun n => eLpNorm (Z n) 2 P) atTop (𝓝 0) := by
    simp_rw [hnorm]
    simpa only [Function.comp_apply, Real.sqrt_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  have hprob : TendstoInMeasure P Z atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun n => (hZ n).1) aestronglyMeasurable_zero (by simpa only [sub_zero] using htend)
  refine ⟨hsq, ?_⟩
  intro ε hε
  simpa only [Z, Pi.zero_apply, edist_eq_enorm_sub, sub_zero] using hprob ε hε

/-- Split a weighted kernel row into the most recent time strip and its
complement. The older part is exponentially suppressed. -/
theorem weightedRow_le_of_recent_energy
    {a t r B b : ℝ} (ha : 0 ≤ a) {k : SpaceTime → ℝ} (hkm : Measurable k)
    (hki : Integrable (fun z => k z ^ 2) intensity)
    (hsupp : ∀ z, t < z.1 → k z = 0)
    (hB : (∫ z, k z ^ 2 ∂intensity) ≤ B)
    (hb : (∫ z in {z : SpaceTime | t - r < z.1}, k z ^ 2 ∂intensity) ≤ b) :
    Integrable (weightedRow a t k) intensity ∧
      (∫ z, weightedRow a t k z ∂intensity) ≤ b + Real.exp (-a * r) * B := by
  let S : Set SpaceTime := {z | t - r < z.1}
  let f (z : SpaceTime) := k z ^ 2
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_fst
  have hm : Measurable (weightedRow a t k) :=
    ((measurable_fst.sub_const t).const_mul a).exp.mul (hkm.pow_const 2)
  have hpoint (z : SpaceTime) : weightedRow a t k z ≤ f z := by
    by_cases hz : t < z.1
    · simp [weightedRow, f, hsupp z hz]
    · have hE := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha
        (sub_nonpos.mpr (le_of_not_gt hz)))
      exact (mul_le_mul_of_nonneg_right hE (sq_nonneg _)).trans_eq (one_mul _)
  have hi : Integrable (weightedRow a t k) intensity := hki.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_of_nonneg (by unfold weightedRow; positivity)).trans_le (hpoint z))
  refine ⟨hi, ?_⟩
  have he (z : SpaceTime) :
      weightedRow a t k z ≤ S.indicator f z + Real.exp (-a * r) * f z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact (hpoint z).trans (le_add_of_nonneg_right (by dsimp [f]; positivity))
    · rw [indicator_of_notMem hz, zero_add]
      have ht : z.1 ≤ t - r := le_of_not_gt hz
      have hE : Real.exp (a * (z.1 - t)) ≤ Real.exp (-a * r) := by
        apply Real.exp_le_exp.mpr
        simpa only [mul_neg, neg_mul] using
          mul_le_mul_of_nonneg_left (show z.1 - t ≤ -r by linarith) ha
      exact mul_le_mul_of_nonneg_right hE (sq_nonneg _)
  have h := integral_mono hi ((hki.indicator hS).add (hki.const_mul _)) he
  rw [integral_add' (hki.indicator hS) (hki.const_mul _), integral_indicator hS, integral_const_mul] at h
  exact h.trans (add_le_add hb (mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le))

/-- A family with bounded total row energy and uniformly small recent
energy admits a single exponential time weight giving any positive gain. -/
theorem exists_weightedRow_gain {J : Type*} (t : J → ℝ) (k : J → SpaceTime → ℝ) {B : ℝ}
    (hkm : ∀ j, Measurable (k j))
    (hki : ∀ j, Integrable (fun z => k j z ^ 2) intensity)
    (hsupp : ∀ j z, t j < z.1 → k j z = 0)
    (hB : ∀ j, (∫ z, k j z ^ 2 ∂intensity) ≤ B)
    (hnear : ∀ ε > 0, ∃ r > 0, ∀ j,
      (∫ z in {z : SpaceTime | t j - r < z.1}, k j z ^ 2 ∂intensity) ≤ ε)
    {q : ℝ} (hq : 0 < q) :
    ∃ a ≥ 0, ∀ j, Integrable (weightedRow a (t j) (k j)) intensity ∧
      (∫ z, weightedRow a (t j) (k j) z ∂intensity) ≤ q := by
  obtain ⟨r, hr, hstrip⟩ := hnear (q / 2) (by positivity)
  have hmul : Tendsto (fun a : ℝ => a * r) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hr).2 tendsto_id
  have htail : Tendsto (fun a : ℝ => Real.exp (-a * r) * B) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, neg_mul, zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)).mul_const B
  obtain ⟨a, ha, htaila⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (htail.eventually_lt_const (by positivity : 0 < q / 2))).exists
  refine ⟨a, ha, fun j => ?_⟩
  have h := weightedRow_le_of_recent_energy ha (r := r) (hkm j) (hki j) (hsupp j)
    (hB j) (hstrip j)
  exact ⟨h.1, h.2.trans (by linarith)⟩


end SBM.SelectionWalshKernelStability
