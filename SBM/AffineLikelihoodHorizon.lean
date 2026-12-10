import SBM.TiltedWalshSpatialLaw
import SBM.ShiftedRectangleValue
import SBM.LikelihoodBasis

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A Walsh process has no further increments after its predictable
integrand vanishes. -/
theorem WhiteNoise.walshProcess_ae_eq_of_timeSupport (W : WhiteNoise F) (k : PredictableL2 F)
    {s t : ℝ} (hst : s ≤ t) (hk : ∀ z, s < z.2.1 → k.val z = 0) :
    W.walshProcess k t =ᵐ[P] W.walshProcess k s := by
  have he : (k.restrictTime t).val = (k.restrictTime s).val := by
    ext z
    change (timeCut Ω t).indicator k.val z = (timeCut Ω s).indicator k.val z
    by_cases hz : z ∈ timeCut Ω s
    · have ht : z ∈ timeCut Ω t := ⟨hz.1, ⟨hz.2.1.1, hz.2.1.2.trans hst⟩, hz.2.2⟩
      rw [indicator_of_mem ht, indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      by_cases ht : z ∈ timeCut Ω t
      · rw [indicator_of_mem ht]
        exact hk z (lt_of_not_ge fun h => hz ⟨ht.1, ⟨ht.2.1.1, h⟩, ht.2.2⟩)
      · rw [indicator_of_notMem ht]
  have hI : W.walshIntegral.integral (k.restrictTime t) =
      W.walshIntegral.integral (k.restrictTime s) := by
    simpa only [one_smul, zero_smul, add_zero] using
      W.walshIntegral.linear 1 0 (k.restrictTime s) (k.restrictTime s) (k.restrictTime t)
        (ae_of_all _ fun z => by simp only [he, one_mul, zero_mul, add_zero])
  have h := W.walshProcess_ae_eq k t
  rw [hI] at h
  exact h.trans (W.walshProcess_ae_eq k s).symm

/-- A terminal affine likelihood on a stopped Walsh coordinate is
still the same affine conditional density on every larger horizon. -/
theorem WhiteNoise.affineLikelihood_condExp_extended (W : WhiteNoise F) (k : PredictableL2 F)
    {s : ℝ} (hk : ∀ z, s < z.2.1 → k.val z = 0) (a : ℝ)
    {L : Ω → ℝ} (hLi : Integrable L P)
    (hL : (fun ω => 1 + a * W.walshProcess k s ω) =ᵐ[P] L)
    (hD : ∀ t ∈ Icc (0 : ℝ) s,
      (fun ω => 1 + a * W.walshProcess k t ω) =ᵐ[P] P[L | F.filtration t])
    {t : ℝ} (ht : 0 ≤ t) :
    (fun ω => 1 + a * W.walshProcess k t ω) =ᵐ[P] P[L | F.filtration t] := by
  by_cases hts : t ≤ s
  · exact hD t ⟨ht, hts⟩
  · have hst := (lt_of_not_ge hts).le
    let D (ω : Ω) := 1 + a * W.walshProcess k s ω
    have hDm : StronglyMeasurable[F.filtration t] D := by
      have hM := ((W.walshProcess_martingale k).1 s).measurable.mono (F.filtration.mono hst) le_rfl
      letI : MeasurableSpace Ω := F.filtration t
      exact (measurable_const.add (hM.const_mul a)).stronglyMeasurable
    have hcond := condExp_of_stronglyMeasurable (F.filtration.le t) hDm (hLi.congr hL.symm)
    have hbefore : (fun ω => 1 + a * W.walshProcess k t ω) =ᵐ[P] D :=
      (W.walshProcess_ae_eq_of_timeSupport k hst hk).mono
        (fun _ h => congrArg (fun z => 1 + a * z) h)
    exact hbefore.trans ((EventuallyEq.of_eq hcond.symm).trans (condExp_congr_ae hL))

/-- Equivalent predictable drift representatives give the same
shifted deterministic Walsh value. -/
theorem WhiteNoise.shiftedWalshValue_congr_drift (W : WhiteNoise F)
    {k q : PredictableL2 F} (h : k.val =ᵐ[noiseProductMeasure P] q.val)
    (g : PredictableL2 F) : W.shiftedWalshValue k g =ᵐ[P] W.shiftedWalshValue q g := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
  unfold shiftedWalshValue
  rw [integral_congr_ae (hω.mono fun _ h => congrArg (· * g.val _) h)]

/-- On two horizons, the reciprocal-density correction for a
stopped integrand agrees on the probability–space-time measure. -/
theorem affineLikelihood_drift_congr_horizon (W : WhiteNoise F) (k : PredictableL2 F)
    {T U a : ℝ} (hTU : T ≤ U) (hk : ∀ z, T < z.2.1 → k.val z = 0)
    {Z Y : ℝ → Ω → ℝ} (hZ : ∀ t, Z t =ᵐ[P] W.walshProcess k t)
    (hY : ∀ t, Y t =ᵐ[P] W.walshProcess k t)
    {g h : PredictableL2 F}
    (hg : g.val = fun z => if z.2.1 ∈ Ioc 0 T then
      (a / max (1 / 2) (1 + a * Z z.2.1 z.1)) * k.val z else 0)
    (hh : h.val = fun z => if z.2.1 ∈ Ioc 0 U then
      (a / max (1 / 2) (1 + a * Y z.2.1 z.1)) * k.val z else 0) :
    g.val =ᵐ[noiseProductMeasure P] h.val := by
  have hm := measurableSet_eq_fun (g.predictable.mono F.predictable_le le_rfl)
    (h.predictable.mono F.predictable_le le_rfl)
  change ∀ᵐ z ∂P.prod intensity, g.val z = h.val z
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  apply (Measure.ae_ae_comm hm).mpr
  refine ae_of_all _ (fun z => ?_)
  filter_upwards [(hZ z.1).trans (hY z.1).symm] with ω hω
  rw [hg, hh]
  by_cases hz : z.1 ∈ Ioc 0 T
  · have hU : z.1 ∈ Ioc 0 U := ⟨hz.1, hz.2.trans hTU⟩
    simp only [if_pos hz, if_pos hU, hω]
  · by_cases hU : z.1 ∈ Ioc 0 U
    · have hT : T < z.1 := lt_of_not_ge fun h => hz ⟨hU.1, h⟩
      simp only [if_neg hz, if_pos hU, hk (ω, z) hT, mul_zero]
    · simp only [if_neg hz, if_neg hU]

end SBM
