import SBM.TemperedLimitInitial
import SBM.PredictableHistory
import SBM.TemperedCompensatorRightLimit

open MeasureTheory Set Filter

namespace SBM

attribute [local irreducible] TemperedPathSpace.testedValue
local instance : ProperSpace (Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici

/-- A measurable transformation of a positive-time field, integrated
against a deterministic spatial test up to time `t`, is adapted. -/
theorem measurable_temperedLimit_timeIntegral (μ : Measure TemperedJointLawSpace)
    (j : Fin 2) (θ ψ : ℝ → ℝ) (hθ : Measurable θ) (hψ : Measurable ψ)
    (t : ℝ) (ht : 0 ≤ t) :
    Measurable[(temperedLimitBasis μ).filtration t]
      (fun q : TemperedLimitSample μ => testedPathTimeIntegral θ ψ t (temperedJointField j q)) := by
  let Ω := TemperedLimitSample μ
  let m₀ : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (TemperedLimitSample μ))
  let F : @StochasticBasis Ω m₀ μ.completion := temperedLimitBasis μ
  let m : MeasurableSpace Ω := (@StochasticBasis.filtration Ω m₀ μ.completion F) t
  let U (ω : Ω) (r x : ℝ) := (temperedJointField j ω).testedValue r x
  let Upos (ω : Ω) (r x : ℝ) := if 0 < r then U ω r x else 0
  have hUpos : Measurable[@StochasticBasis.predictable Ω m₀ μ.completion F]
      (fun z : Ω × SpaceTime => Upos z.1 z.2.1 z.2.2) :=
    predictable_temperedJointField μ j
  have hHist := @StochasticBasis.measurable_history Ω m₀ μ.completion F t ht Upos hUpos
  letI : MeasurableSpace Ω := m
  let G (z : (Ω × ℝ) × ℝ) := ψ z.2 * θ (if z.1.2 ≤ t then Upos z.1.1 z.1.2 z.2 else 0)
  have hCoords : Measurable (fun z : (Ω × ℝ) × ℝ => (z.1.1, (z.1.2, z.2)) :
      (Ω × ℝ) × ℝ → Ω × SpaceTime) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable G := (hψ.comp measurable_snd).mul (hθ.comp (hHist.comp hCoords))
  have hI : Measurable (fun ω : Ω => ∫ r in Ioc 0 t, ∫ x, G ((ω, r), x)) :=
    ((hG.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).integral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Ioc 0 t))).measurable
  convert hI using 1
  funext ω
  rw [testedPathTimeIntegral_eq_intervalIntegral θ ψ ht, intervalIntegral.integral_of_le ht]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp only [G, if_pos hr.2, Upos, if_pos hr.1, U]

/-- Both spatial and time-integrated linear path tests are adapted on
the completed joint basis. -/
theorem measurable_temperedLimit_testedDrift (μ : Measure TemperedJointLawSpace)
    (j : Fin 2) (φ ψ : ℝ → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ)
    (initial : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    Measurable[(temperedLimitBasis μ).filtration t]
      (fun q : TemperedLimitSample μ => testedPathDrift φ ψ initial t (temperedJointField j q)) := by
  let Ω := TemperedLimitSample μ
  let m₀ : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (TemperedLimitSample μ))
  let F : @StochasticBasis Ω m₀ μ.completion := temperedLimitBasis μ
  let m : MeasurableSpace Ω := (@StochasticBasis.filtration Ω m₀ μ.completion F) t
  let U (ω : Ω) (r x : ℝ) := (temperedJointField j ω).testedValue r x
  have hPair : Measurable[m] (fun q : Ω => testedPathPairing id φ (temperedJointField j q) t) := by
    let H (x : ℝ) (q : Ω) := U q t x
    have hH (x : ℝ) : Measurable[m] (H x) :=
      measurable_temperedLimit_observations μ t (.inl (j, ⟨t, ht, le_rfl⟩, x))
    have hCont (q : Ω) : Continuous (fun x => H x q) := by
      have hArg : Continuous (fun x : ℝ => (temperedJointField j q, t, x)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      exact TemperedPathSpace.continuous_testedValue.comp hArg
    letI : MeasurableSpace Ω := m
    have hf : Measurable (fun z : Ω × ℝ => φ z.2 * H z.2 z.1) :=
      (hφ.comp measurable_snd).mul ((measurable_uncurry_of_continuous_of_measurable hCont hH).comp measurable_swap)
    exact (hf.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have hTime := measurable_temperedLimit_timeIntegral μ j id ψ measurable_id hψ t ht
  exact (hPair.sub_const initial).sub (hTime.const_mul (1 / 2))

end SBM
