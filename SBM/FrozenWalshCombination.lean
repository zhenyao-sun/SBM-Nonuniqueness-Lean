import SBM.FrozenBackwardWalshProcess
import SBM.FrozenShiftedScalarTest

open MeasureTheory Set Filter Function

namespace SBM

open SBM.SelectionBackwardLocalization

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

def PredictableL2.addScaled (g h : PredictableL2 F) (θ : ℝ) : PredictableL2 F where
  val := fun z => g.val z + θ * h.val z
  predictable := g.predictable.add (h.predictable.const_mul θ)
  squareIntegrable := g.squareIntegrable.add (h.squareIntegrable.const_mul θ)

/-- Linearity of the same-noise martingale at each deterministic time. -/
theorem WhiteNoise.walshProcess_add_scaled (W : WhiteNoise F) (g h : PredictableL2 F)
    (θ t : ℝ) :
    W.walshProcess (g.addScaled h θ) t =ᵐ[P]
      fun ω => W.walshProcess g t ω + θ * W.walshProcess h t ω := by
  let G := (g.addScaled h θ).restrictTime t
  let gₜ := g.restrictTime t
  let hₜ := h.restrictTime t
  have he : W.walshIntegral.integral G = W.walshIntegral.integral gₜ + θ • W.walshIntegral.integral hₜ := by
    simpa only [one_smul] using W.walshIntegral.linear 1 θ gₜ hₜ G (ae_of_all _ fun z => by
      change (timeCut Ω t).indicator (g.addScaled h θ).val z =
        1 * (timeCut Ω t).indicator g.val z + θ * (timeCut Ω t).indicator h.val z
      by_cases hz : z ∈ timeCut Ω t <;> simp [hz, PredictableL2.addScaled])
  filter_upwards [W.walshProcess_ae_eq (g.addScaled h θ) t, W.walshProcess_ae_eq g t,
    W.walshProcess_ae_eq h t, Lp.coeFn_add (W.walshIntegral.integral gₜ) (θ • W.walshIntegral.integral hₜ),
    Lp.coeFn_smul θ (W.walshIntegral.integral hₜ)] with ω hG hg hh hAdd hSm
  change _ = _ at hG
  rw [hG, he, hAdd, Pi.add_apply, hSm, Pi.smul_apply, smul_eq_mul, hg, hh]

/-- The square compensator of a linear combination keeps its
mixed spatial term. -/
theorem PredictableL2.crossEnergy_addScaled
    (g h : PredictableL2 F) (θ t : ℝ) :
    (g.addScaled h θ).crossEnergy (g.addScaled h θ) t =ᵐ[P]
      fun ω => g.crossEnergy g t ω + (2 * θ) * g.crossEnergy h t ω + θ ^ 2 * h.crossEnergy h t ω := by
  let gₜ := g.restrictTime t
  let hₜ := h.restrictTime t
  let G := (g.addScaled h θ).restrictTime t
  have he (z : Ω × SpaceTime) : G.val z = gₜ.val z + θ * hₜ.val z := by
    change (timeCut Ω t).indicator (g.addScaled h θ).val z =
      (timeCut Ω t).indicator g.val z + θ * (timeCut Ω t).indicator h.val z
    by_cases hz : z ∈ timeCut Ω t <;> simp [hz, PredictableL2.addScaled]
  filter_upwards [(gₜ.squareIntegrable.integrable_mul gₜ.squareIntegrable).prod_right_ae,
    (gₜ.squareIntegrable.integrable_mul hₜ.squareIntegrable).prod_right_ae,
    (hₜ.squareIntegrable.integrable_mul hₜ.squareIntegrable).prod_right_ae] with ω hgg hgh hhh
  change (∫ p, G.val (ω, p) * G.val (ω, p) ∂intensity) =
    (∫ p, gₜ.val (ω, p) * gₜ.val (ω, p) ∂intensity) +
      (2 * θ) * (∫ p, gₜ.val (ω, p) * hₜ.val (ω, p) ∂intensity) +
      θ ^ 2 * (∫ p, hₜ.val (ω, p) * hₜ.val (ω, p) ∂intensity)
  have hPoly (p : SpaceTime) : G.val (ω, p) * G.val (ω, p) =
     gₜ.val (ω, p) * gₜ.val (ω, p) + (2 * θ) * (gₜ.val (ω, p) * hₜ.val (ω, p)) +
       θ ^ 2 * (hₜ.val (ω, p) * hₜ.val (ω, p)) := by rw [he]; ring
  simp_rw [hPoly]
  change Integrable (fun p : SpaceTime => gₜ.val (ω, p) * gₜ.val (ω, p)) intensity at hgg
  change Integrable (fun p : SpaceTime => gₜ.val (ω, p) * hₜ.val (ω, p)) intensity at hgh
  change Integrable (fun p : SpaceTime => hₜ.val (ω, p) * hₜ.val (ω, p)) intensity at hhh
  have hAdd := integral_add (hgg.add (hgh.const_mul (2 * θ))) (hhh.const_mul (θ ^ 2))
  simp only [Pi.add_apply] at hAdd
  rw [hAdd, integral_add hgg (hgh.const_mul (2 * θ)), integral_const_mul, integral_const_mul]

/-- Integrable test rates stay integrable when the observation time is
translated to start at zero. -/
theorem integrable_frozen_shift_test {a T : ℝ} {b : ℝ → Ω → ℝ}
    (hB : Integrable (fun z : Ω × ℝ => b z.2 z.1)
      (P.prod (volume.restrict (Ioc a (a + T))))) :
    Integrable (fun z : Ω × ℝ => b (a + z.2) z.1)
      (P.prod (volume.restrict (Ioc 0 T))) := by
  have hEmb : MeasurableEmbedding (fun t : ℝ => a + t) :=
    (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
  have hPre : (fun t : ℝ => a + t) ⁻¹' Ioc a (a + T) = Ioc 0 T := by
    ext t
    change (a < a + t ∧ a + t ≤ a + T) ↔ 0 < t ∧ t ≤ T
    constructor
    · exact fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hShift := (measurePreserving_add_left volume a).restrict_preimage_emb hEmb (Ioc a (a + T))
  rw [hPre] at hShift
  exact ((MeasurePreserving.id P).prod hShift).integrable_comp_of_integrable hB

/-- Changing a shifted time primitive back to the absolute time
coordinate. The closed endpoint carries zero Lebesgue mass. -/
theorem frozen_shift_test_primitive {a t : ℝ} (ht : 0 ≤ t) (f : ℝ → ℝ) :
    (∫ s in Ioc 0 t, f (a + s)) = ∫ s in a..a + t, f s := by
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_comp_add_left, add_zero]

/-- The shifted compensator density is jointly integrable. -/
theorem PredictableL2.integrable_frozen_shift_crossRate (g h : PredictableL2 F)
    {a T : ℝ} (ha : 0 ≤ a) :
    Integrable (fun z : Ω × ℝ => g.crossRate h z.1 (a + z.2))
      (P.prod (volume.restrict (Ioc 0 T))) :=
  integrable_frozen_shift_test (b := fun t ω => g.crossRate h ω t)
    (g.integrable_crossRate h (s := a) (t := a + T) ha)

/-- The clock shift changes a Walsh compensator into the time primitive
of its shifted actual spatial cross rate. -/
theorem PredictableL2.frozen_shift_crossEnergy (g h : PredictableL2 F)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (fun ω => g.crossEnergy h (a + t) ω - g.crossEnergy h a ω) =ᵐ[P]
      fun ω => ∫ s in Ioc 0 t, g.crossRate h ω (a + s) := by
  have hAt : 0 ≤ a + t := add_nonneg ha ht
  have hI := g.integrable_crossRate h (s := 0) (t := a + t) le_rfl
  filter_upwards [g.crossEnergy_ae_eq_integral_crossRate h hAt, g.crossEnergy_ae_eq_integral_crossRate h ha,
    hI.prod_right_ae] with ω hEnd hStart hω
  have hω' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hAt).2 hω
  have h0a : IntervalIntegrable (g.crossRate h ω) volume 0 a :=
    hω'.mono_set (uIcc_subset_uIcc (left_mem_uIcc (a := (0 : ℝ)) (b := a + t))
      (by rw [uIcc_of_le hAt]; exact ⟨ha, le_add_of_nonneg_right ht⟩))
  have haT : IntervalIntegrable (g.crossRate h ω) volume a (a + t) :=
    hω'.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le hAt]; exact ⟨ha, le_add_of_nonneg_right ht⟩) right_mem_uIcc)
  change g.crossEnergy h (a + t) ω - g.crossEnergy h a ω = _
  rw [hEnd, hStart, frozen_shift_test_primitive ht, ← intervalIntegral.integral_add_adjacent_intervals h0a haT]
  ring

end SBM
