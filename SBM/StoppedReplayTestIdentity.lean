import SBM.RegularizedReplayResponseProcess
import SBM.WalshStoppedProcess

open MeasureTheory ProbabilityTheory Set Filter Function

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- A tested field represented by one Walsh process plus an integrable
drift has a continuous version. Its value at the stopped time uses the
actual stopped Walsh process and the stopped drift primitive. -/
theorem WhiteNoise.exists_continuous_stopped_tested_version (W : WhiteNoise F)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    {T : ℝ} (hT : 0 ≤ T) (g : PredictableL2 F)
    (H : ℝ → Ω → ℝ) (init : Ω → ℝ) (b : Ω → ℝ → ℝ)
    (hb : ∀ᵐ ω ∂P, IntervalIntegrable (b ω) volume 0 T)
    (hEq : ∀ t ∈ Icc 0 T, H t =ᵐ[P] fun ω =>
      init ω + W.walshProcess g t ω + ∫ r in 0..t, b ω r) :
    let k := g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)
    ∃ V : ℝ → Ω → ℝ,
      (∀ᵐ ω ∂P, ContinuousOn (fun t => V t ω) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, V t =ᵐ[P] H t) ∧
      ∀ t ∈ Icc 0 T, (fun ω => V (min t (τ ω)) ω) =ᵐ[P]
        fun ω => init ω + W.walshProcess k t ω +
          ∫ r in 0..t, if r ≤ τ ω then b ω r else 0 := by
  intro k
  obtain ⟨Y, Z, hYc, _, hY, hZ, hStop⟩ := W.exists_continuous_stopped_walshProcess hτ hτ₀ g
  let V (t : ℝ) (ω : Ω) := init ω + Y t ω + ∫ r in 0..t, b ω r
  refine ⟨V, ?_, ?_, ?_⟩
  · filter_upwards [hb] with ω hb
    have hCont := intervalIntegral.continuousOn_primitive_interval' hb (left_mem_uIcc (a := 0) (b := T))
    have hPrim : ContinuousOn (fun t => ∫ r in 0..t, b ω r) (Icc 0 T) := by
      simpa only [uIcc_of_le hT] using hCont
    exact (continuousOn_const.add (hYc ω).1.continuousOn).add hPrim
  · intro t ht
    filter_upwards [hY t, hEq t ht] with ω hy he
    simp only [V, hy, he]
  · intro t ht
    filter_upwards [hStop, hZ t] with ω hStop hZ
    have hMin : 0 ≤ min t (τ ω) := le_min ht.1 (hτ₀ ω)
    have hCut : (∫ r in 0..min t (τ ω), b ω r) =
        ∫ r in 0..t, if r ≤ τ ω then b ω r else 0 := by
      rw [intervalIntegral.integral_of_le hMin, intervalIntegral.integral_of_le ht.1]
      have hE : Ioc 0 (min t (τ ω)) = Ioc 0 t ∩ Iic (τ ω) := by
        ext r
        simp
      rw [hE, inter_comm, ← Measure.restrict_restrict measurableSet_Iic]
      exact (integral_indicator measurableSet_Iic).symm
    change init ω + Y (min t (τ ω)) ω + _ = _
    rw [← hStop t, hZ, hCut]


omit [IsProbabilityMeasure P] in
/-- On a frozen observation interval the stopped mixed Walsh rate is
literally the spatial product of the two coefficients and the test.
Restricting the test to the stopping time inserts the active indicator. -/
theorem PredictableL2.crossRate_frozen_test
    (k g : PredictableL2 F) {a T : ℝ} (ha : 0 ≤ a)
    (v u : Field Ω) (φ : ℝ → ℝ)
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun z => v z.1 z.2.1 z.2.2)))
    (hg : ∀ z, g.val z = if 0 < z.2.1 ∧ z.2.1 < T then φ z.2.2 * u z.1 z.2.1 z.2.2 else 0)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτ₀ : ∀ ω, 0 ≤ τ ω)
    {r : ℝ} (hr : r ∈ Ioo a T) (ω : Ω) :
    k.crossRate (g.restrict {z | z.2.1 ≤ τ z.1} (F.predictable_throughStoppingTime hτ hτ₀)) ω r =
      if r ≤ τ ω then ∫ x, φ x * u ω r x * v ω r x else 0 := by
  have hv (x : ℝ) : k.val (ω, r, x) = v ω r x := by
    rw [hk, indicator_of_mem, indicator_of_mem]
    · exact ⟨mem_univ _, ⟨ha.trans_lt hr.1, hr.2.le⟩, mem_univ _⟩
    · exact fun h => hr.1.not_ge h.2.1.2
  unfold PredictableL2.crossRate
  by_cases h : r ≤ τ ω
  · rw [if_pos h]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change k.val (ω, r, x) * {z : Ω × SpaceTime | z.2.1 ≤ τ z.1}.indicator g.val (ω, r, x) = _
      rw [hv, indicator_of_mem (show (ω, r, x) ∈ {z : Ω × SpaceTime | z.2.1 ≤ τ z.1} from h),
        hg, if_pos ⟨ha.trans_lt hr.1, hr.2⟩]
      ring
  · rw [if_neg h]
    have he (x : ℝ) : (g.restrict {z | z.2.1 ≤ τ z.1}
        (F.predictable_throughStoppingTime hτ hτ₀)).val (ω, r, x) = 0 :=
      indicator_of_notMem (show (ω, r, x) ∉ {z : Ω × SpaceTime | z.2.1 ≤ τ z.1} from h) _
    simp [he]


open private intensity_restrict_interval from SBM.WalshCrossRate
open private ae_time_ne from SBM.RegularizedWeakMartingale

omit [IsProbabilityMeasure P] [MeasurableSpace Ω] in
/-- A spacetime source tested against a bounded spatial function is its
time primitive. Changing the strict time cutoff to a closed right
endpoint does not change this deterministic integral. -/
theorem tested_source_eq_time_primitive {t : ℝ} (ht : 0 ≤ t)
    {S : SpaceTime → ℝ} (hS : Integrable S intensity)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    (∫ p, (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) * S p ∂intensity) =
      ∫ r in (0 : ℝ)..t, ∫ x, φ x * S (r, x) := by
  let J := Ioc (0 : ℝ) t ×ˢ (univ : Set ℝ)
  have hJ : MeasurableSet J := measurableSet_Ioc.prod MeasurableSet.univ
  have hProd : Integrable (fun p : SpaceTime => φ p.2 * S p) intensity :=
    hS.bdd_mul (hφ.comp measurable_snd).aestronglyMeasurable
      ⟨B, fun p => by simpa only [Real.norm_eq_abs] using hB p.2⟩
  have hCut : (fun p : SpaceTime => (if 0 < p.1 ∧ p.1 < t then φ p.2 else 0) * S p) =ᵐ[intensity]
      J.indicator (fun p => φ p.2 * S p) := by
    filter_upwards [ae_time_ne t] with p hp
    by_cases h : p.1 ∈ Ioc 0 t
    · have h' : 0 < p.1 ∧ p.1 < t := ⟨h.1, lt_of_le_of_ne h.2 hp⟩
      simp [J, h, h']
    · have h' : ¬(0 < p.1 ∧ p.1 < t) := fun he => h ⟨he.1, he.2.le⟩
      simp [J, h, h']
  have hμ : intensity.restrict J = (volume.restrict (Ioc 0 t)).prod (volume : Measure ℝ) :=
    intensity_restrict_interval (s := 0) (t := t) le_rfl
  rw [integral_congr_ae hCut, integral_indicator hJ, intervalIntegral.integral_of_le ht]
  have hi : Integrable (fun p : SpaceTime => φ p.2 * S p) (intensity.restrict J) := hProd.integrableOn
  rw [hμ] at hi ⊢
  exact integral_prod _ hi

end SBM
