import SBM.WhiteNoiseCoordinate
import BrownianMotion.Continuity.KolmogorovChentsov
import BrownianMotion.Gaussian.Moment

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace SBM

theorem integral_gaussian_fourth_centered (v : ℝ≥0) :
    (∫ x, x ^ 4 ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have h := centralMoment_fun_two_mul_gaussianReal 0 (NNReal.sqrt v) 2
  rw [NNReal.sq_sqrt] at h
  norm_num [centralMoment, Nat.doubleFactorial, integral_id_gaussianReal] at h
  have hpow : Real.sqrt (v : ℝ) ^ 4 = (v : ℝ) ^ 2 := by
    have hs : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt v.property
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs]
  rw [h, hpow, mul_comm]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : StochasticBasis Ω P}

private theorem WhiteNoise.coordinate_fourth_increment
    (W : WhiteNoise F) (B : Set ℝ) (hB : MeasurableSet B) (hfin : volume B < ∞)
    (s t : ℝ≥0) (hst : s ≤ t) :
    (∫⁻ ω, edist (W.coordinate B hB hfin t ω) (W.coordinate B hB hfin s ω) ^ (4 : ℝ) ∂P) =
      (3 * ((volume B).toNNReal) ^ 2 : ℝ≥0) * edist t s ^ (2 : ℝ) := by
  let X := fun ω => W.coordinate B hB hfin t ω - W.coordinate B hB hfin s ω
  let v := (((t : ℝ) - s) * (volume B).toReal).toNNReal
  have hXp : Measurable X :=
    ((W.measurable_coordinate B hB hfin t).mono (F.filtration.le _) le_rfl).sub
      ((W.measurable_coordinate B hB hfin s).mono (F.filtration.le _) le_rfl)
  have hmap : Measure.map X P = gaussianReal 0 v := W.map_coordinate_increment B hB hfin s t hst
  have hp (x : ℝ) : (ENNReal.ofReal |x|) ^ (4 : ℝ) = ENNReal.ofReal (x ^ 4) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _)]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  have hgi : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
    have hLp := memLp_id_gaussianReal' (μ := 0) (v := v) 4 (by simp)
    simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, id_eq]
      using (hLp.integrable_norm_pow' (p := 4))
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂P := by
      simp only [edist_dist, Real.dist_eq, hp, X]
    _ = ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂gaussianReal 0 v := by
      rw [← hmap, lintegral_map (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 4))) hXp]
    _ = ENNReal.ofReal (3 * (v : ℝ) ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => by positivity),
        integral_gaussian_fourth_centered]
    _ = _ := by
      have hd : 0 ≤ (t : ℝ) - s := sub_nonneg.2 hst
      have hEd : edist t s = ENNReal.ofReal ((t : ℝ) - s) := by
        rw [edist_dist]
        change ENNReal.ofReal (dist (t : ℝ) (s : ℝ)) = _
        rw [Real.dist_eq, abs_of_nonneg hd]
      rw [hEd, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      rw [Real.coe_toNNReal _ (mul_nonneg hd ENNReal.toReal_nonneg)]
      simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_pow]
      rw [ENNReal.ofReal_mul (by norm_num), mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow hd, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne,
        ENNReal.ofReal_ofNat, ENNReal.coe_toNNReal hfin.ne]
      ring

/-- Each finite-volume spatial coordinate of white noise has an adapted
continuous modification. -/
theorem WhiteNoise.exists_continuous_coordinate [IsProbabilityMeasure P]
    (W : WhiteNoise F) (B : Set ℝ) (hB : MeasurableSet B) (hfin : volume B < ∞) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      (∀ t : ℝ≥0, Measurable[F.filtration (t : ℝ)] (Y t)) ∧
      (∀ t, Y t =ᵐ[P] W.coordinate B hB hfin t) ∧
      ∀ ω, Continuous (fun t => Y t ω) := by
  have hK : IsKolmogorovProcess (W.coordinate B hB hfin) P 4 2
      (3 * (volume B).toNNReal ^ 2) := by
    constructor
    · intro s t
      exact measurable_pair_of_measurable (fun t =>
        (W.measurable_coordinate B hB hfin t).mono (F.filtration.le _) le_rfl) s t
    · intro s t
      rcases le_total s t with h | h
      · simp_rw [edist_comm (W.coordinate B hB hfin s _), edist_comm s t]
        exact (W.coordinate_fourth_increment B hB hfin s t h).le
      · exact (W.coordinate_fourth_increment B hB hfin t s h).le
    · norm_num
    · norm_num
  obtain ⟨Y, hYm, hYeq, hHolder⟩ := exists_modification_holder'
    isCoverWithBoundedCoveringNumber_Ico_nnreal hK.IsAEKolmogorovProcess
    (fun _ => by finiteness) (by norm_num) (by norm_num)
  refine ⟨Y, fun t => F.measurable_of_ae_eq t.property
    (W.measurable_coordinate B hB hfin t) (hYeq t).symm, hYeq, ?_⟩
  intro ω
  apply continuous_iff_continuousAt.2
  intro t
  obtain ⟨U, hU, hHU⟩ := hHolder ω t
  obtain ⟨C, hC⟩ := hHU (1 / 8) (by norm_num) (by norm_num)
  exact (hC.continuousOn (by norm_num)).continuousAt hU

end SBM
