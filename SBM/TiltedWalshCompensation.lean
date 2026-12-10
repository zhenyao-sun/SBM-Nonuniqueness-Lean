import SBM.TiltedCompensation

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

/-- Restrict the filtration to a compact nonnegative time interval. -/
def StochasticBasis.intervalFiltration (F : StochasticBasis Ω P) (T : ℝ) :
    Filtration (Icc (0 : ℝ) T) mΩ :=
  ⟨fun t => F.filtration t, fun _ _ h => F.filtration.mono h, fun t => F.filtration.le t⟩

omit [IsProbabilityMeasure P] in
theorem integrable_likelihoodMeasure_of_bounded {L X : Ω → ℝ}
    (hL : Measurable L) (hL₀ : ∀ ω, 0 ≤ L ω) {C : ℝ}
    (hLb : ∀ᵐ ω ∂P, L ω ≤ C) (hX : Integrable X P) :
    Integrable X (likelihoodMeasure P L) ∧ Integrable (L * X) P := by
  have hi : Integrable (L * X) P := by
    apply (hX.norm.const_mul C).mono' (hL.aestronglyMeasurable.mul hX.aestronglyMeasurable)
    filter_upwards [hLb] with ω hω
    simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (hL₀ ω)]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  refine ⟨?_, hi⟩
  apply (integrable_withDensity_iff_integrable_smul' hL.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa only [ENNReal.toReal_ofReal (hL₀ _), smul_eq_mul, Pi.mul_apply] using hi

/-- For an affine Walsh likelihood, the original product martingale
is supplied by the Walsh cross-energy identity. Any adapted correction
with the corresponding integrated-density identity yields a martingale
for the corrected Walsh process under the likelihood. -/
theorem WhiteNoise.martingale_walshProcess_sub_under_affineLikelihood
    (W : WhiteNoise F) (k g : PredictableL2 F) (a T : ℝ) {L : Ω → ℝ}
    (hL : Measurable L) (hLi : Integrable L P) (hL₀ : ∀ ω, 0 ≤ L ω)
    (hmean : (∫ ω, L ω ∂P) = 1) {C : ℝ} (hLb : ∀ᵐ ω ∂P, L ω ≤ C)
    (hD : ∀ t ∈ Icc (0 : ℝ) T, (fun ω => 1 + a * W.walshProcess k t ω) =ᵐ[P] P[L | F.filtration t])
    (V : ℝ → Ω → ℝ) (hVm : ∀ t ∈ Icc (0 : ℝ) T, StronglyMeasurable[F.filtration t] (V t))
    (hVi : ∀ t ∈ Icc (0 : ℝ) T, Integrable (V t) (likelihoodMeasure P L))
    (hV : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      ∀ A : Set Ω, MeasurableSet[F.filtration s] A →
      (∫ ω in A, (V t - V s) ω ∂likelihoodMeasure P L) =
        ∫ ω in A, a * (k.crossEnergy g t ω - k.crossEnergy g s ω) ∂P) :
    Martingale (fun t : Icc (0 : ℝ) T => W.walshProcess g t - V t)
      (F.intervalFiltration T) (likelihoodMeasure P L) := by
  let ℱ := F.intervalFiltration T
  let X : Icc (0 : ℝ) T → Ω → ℝ := fun t => W.walshProcess g t
  let D (t : Icc (0 : ℝ) T) (ω : Ω) := 1 + a * W.walshProcess k t ω
  let E (t : Icc (0 : ℝ) T) (ω : Ω) := a * k.crossEnergy g t ω
  let Z (t : Icc (0 : ℝ) T) := W.crossCompensated k g t
  have hXm : Martingale X ℱ P := ⟨fun t => (W.walshProcess_martingale g).1 t,
    fun s t h => (W.walshProcess_martingale g).2 s t h⟩
  have hZm : Martingale Z ℱ P := by
    let lift (t : Icc (0 : ℝ) T) : ℝ≥0 := ⟨t, t.property.1⟩
    exact ⟨fun t => (W.crossCompensated_martingale k g).1 (lift t),
      fun s t h => (W.crossCompensated_martingale k g).2 (lift s) (lift t) h⟩
  have hprod : (fun t => D t * X t - E t) = X + a • Z := by
    funext t ω
    simp only [D, X, E, Z, WhiteNoise.crossCompensated, Pi.mul_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hprodM : Martingale (fun t => D t * X t - E t) ℱ P := by
    rw [hprod]
    exact hXm.add (hZm.smul a)
  have hXi (t : Icc (0 : ℝ) T) := integrable_likelihoodMeasure_of_bounded hL hL₀ hLb (hXm.integrable t)
  refine martingale_likelihoodMeasure_sub_of_compensated ℱ hL hLi hL₀ hmean
    hXm.1 (fun t => hVm t t.property) (fun t => (hXi t).1) (fun t => hVi t t.property)
    (fun t => (hXi t).2) (fun t => hD t t.property)
    (fun t => (k.integrable_crossEnergy g t).const_mul _) hprodM ?_
  intro s t hst A hA
  simpa only [E, Pi.sub_apply, mul_sub] using hV s s.property t t.property hst A hA

end SBM
