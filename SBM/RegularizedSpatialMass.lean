import SBM.RegularizedHeatConditionalMean
import SBM.TestedFreeHeat

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace SBM

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- An integrable spatial field can be conditionally averaged pointwise
before integrating in space. The representative on the right is jointly
measurable with respect to the conditioning sigma field. -/
theorem condExp_spatialIntegral_of_pointwise (F : Filtration ℝ mΩ) (s : ℝ)
    {u v : Ω × ℝ → ℝ} (hu : Integrable u (P.prod volume))
    (hv : Integrable v (P.prod volume))
    (hvm : Measurable[(F s).prod (borel ℝ)] v)
    (hcond : ∀ᵐ x ∂(volume : Measure ℝ),
      P[(fun ω => u (ω, x)) | F s] =ᵐ[P] fun ω => v (ω, x)) :
    P[(fun ω => ∫ x, u (ω, x)) | F s] =ᵐ[P] fun ω => ∫ x, v (ω, x) := by
  have hvs : StronglyMeasurable[F s] (fun ω => ∫ x, v (ω, x)) := by
    letI : MeasurableSpace Ω := F s
    exact hvm.stronglyMeasurable.integral_prod_right'
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hu.integral_prod_left
    (fun _ _ _ => hv.integral_prod_left.integrableOn) ?_ hvs.aestronglyMeasurable
  intro A hA _
  have hr : (P.restrict A).prod (volume : Measure ℝ) = (P.prod volume).restrict (A ×ˢ univ) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := P) (ν := (volume : Measure ℝ)) A univ)
  have huA : Integrable u ((P.restrict A).prod volume) := by
    rw [hr]
    exact hu.integrableOn
  have hvA : Integrable v ((P.restrict A).prod volume) := by
    rw [hr]
    exact hv.integrableOn
  calc
    (∫ ω in A, ∫ x, v (ω, x) ∂volume ∂P) =
      ∫ x, ∫ ω in A, v (ω, x) ∂P ∂volume := integral_integral_swap (f := fun ω x => v (ω, x)) hvA
    _ = ∫ x, ∫ ω in A, u (ω, x) ∂P ∂volume := by
      apply integral_congr_ae
      filter_upwards [hcond, hu.prod_left_ae] with x hx hxi
      calc
        (∫ ω in A, v (ω, x) ∂P) =
          ∫ ω in A, P[(fun ω => u (ω, x)) | F s] ω ∂P :=
            integral_congr_ae (ae_restrict_of_ae hx.symm)
        _ = ∫ ω in A, u (ω, x) ∂P := setIntegral_condExp (F.le s) hxi hA
    _ = ∫ ω in A, ∫ x, u (ω, x) ∂volume ∂P := (integral_integral_swap (f := fun ω x => u (ω, x)) huA).symm

/-- A jointly measurable nonnegative field with an integrable spatial
envelope for its pointwise expected values has integrable total mass. -/
theorem integrable_spatialField_of_nonneg_mean {u : Ω × ℝ → ℝ}
    (hu : Measurable u) (h₀ : ∀ p, 0 ≤ u p)
    (hi : ∀ x, Integrable (fun ω => u (ω, x)) P)
    {f : ℝ → ℝ} (hf : Integrable f) (hmean : ∀ x, (∫ ω, u (ω, x) ∂P) = f x) :
    Integrable u (P.prod volume) := by
  refine (integrable_prod_iff' hu.aestronglyMeasurable).2 ⟨ae_of_all _ hi, ?_⟩
  simpa only [Real.norm_of_nonneg (h₀ _), hmean] using hf

open private tested_heatFlow_symm from SBM.TestedFreeHeat

/-- Conditional heat transport for any bounded measurable spatial test. -/
theorem condExp_spatialTest_of_heat (F : Filtration ℝ mΩ) (s : ℝ)
    {u v : Ω × ℝ → ℝ} (hu : Integrable u (P.prod volume))
    (hv : Integrable v (P.prod volume)) (hvm : Measurable[(F s).prod (borel ℝ)] v)
    (hv₀ : ∀ p, 0 ≤ v p) {l : ℝ} (hl : 0 < l)
    (hcond : ∀ x, P[(fun ω => u (ω, x)) | F s] =ᵐ[P]
      fun ω => heatFlow (fun y => v (ω, y)) l x)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    P[(fun ω => ∫ x, φ x * u (ω, x)) | F s] =ᵐ[P]
      fun ω => ∫ x, heatFlow φ l x * v (ω, x) := by
  let w (p : Ω × ℝ) := heatFlow (fun y => v (p.1, y)) l p.2
  have hwm : Measurable[(F s).prod (borel ℝ)] w := by
    letI : MeasurableSpace Ω := F s
    have hKernel : Measurable[((F s).prod (borel ℝ)).prod (borel ℝ)]
        (fun z : (Ω × ℝ) × ℝ => heatKernel l (z.1.2 - z.2) * v (z.1.1, z.2)) :=
      ((continuous_heatKernel hl).measurable.comp
        ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
        (hvm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have hIntegral := (hKernel.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ))).measurable
    simpa only [w, heatFlow, if_pos hl] using hIntegral
  have hw₀ (p : Ω × ℝ) : 0 ≤ w p := heatFlow_nonneg_of_nonneg (fun y => hv₀ (p.1, y)) l p.2
  have hwambient : Measurable w := hwm.mono
    (sup_le_sup (MeasurableSpace.comap_mono (F.le s)) le_rfl) le_rfl
  have hw : Integrable w (P.prod volume) := by
    refine (integrable_prod_iff hwambient.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact hv.prod_right_ae.mono fun ω hω => integrable_heatFlow_L1 hω l
    · simp only [Real.norm_of_nonneg (hw₀ _)]
      exact hv.integral_prod_left.congr (hv.prod_right_ae.mono fun ω hω =>
        (integral_heatFlow_eq hω l).symm)
  have hmulInt {a : Ω × ℝ → ℝ} (ha : Integrable a (P.prod volume)) :
      Integrable (fun p : Ω × ℝ => φ p.2 * a p) (P.prod volume) := by
    refine (ha.norm.const_mul B).mono'
      ((hφ.comp measurable_snd).aestronglyMeasurable.mul ha.aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => by
      rw [norm_mul, Real.norm_eq_abs (φ p.2)]
      exact mul_le_mul_of_nonneg_right (hB p.2) (norm_nonneg _)
  have hwmul : Measurable[(F s).prod (borel ℝ)] (fun p : Ω × ℝ => φ p.2 * w p) := by
    letI : MeasurableSpace Ω := F s
    exact (hφ.comp measurable_snd).mul hwm
  have hMulCond (x : ℝ) :
      P[(fun ω => φ x * u (ω, x)) | F s] =ᵐ[P] fun ω => φ x * w (ω, x) := by
    have hs := condExp_smul (μ := P) (φ x) (fun ω => u (ω, x)) (F s)
    filter_upwards [hs, hcond x] with ω hω hx
    simpa only [Pi.smul_apply, smul_eq_mul, w, hx] using hω
  have hPair := condExp_spatialIntegral_of_pointwise F s (hmulInt hu)
    (hmulInt hw) hwmul (ae_of_all _ hMulCond)
  refine hPair.trans (hv.prod_right_ae.mono fun ω hω => ?_)
  have hvmω : Measurable (fun x => v (ω, x)) := by
    letI : MeasurableSpace Ω := F s
    exact hvm.comp measurable_prodMk_left
  exact tested_heatFlow_symm hvmω hω hφ hB l


/-- The heat conditional mean of integrable nonnegative fields implies
the conditional conservation of their spatial masses. -/
theorem condExp_spatialMass_of_heat (F : Filtration ℝ mΩ) (s : ℝ)
    {u v : Ω × ℝ → ℝ} (hu : Integrable u (P.prod volume))
    (hv : Integrable v (P.prod volume)) (hvm : Measurable[(F s).prod (borel ℝ)] v)
    (hv₀ : ∀ p, 0 ≤ v p) {l : ℝ} (hl : 0 < l)
    (hcond : ∀ x, P[(fun ω => u (ω, x)) | F s] =ᵐ[P]
      fun ω => heatFlow (fun y => v (ω, y)) l x) :
    P[(fun ω => ∫ x, u (ω, x)) | F s] =ᵐ[P] fun ω => ∫ x, v (ω, x) := by
  have hone (x : ℝ) : heatFlow (fun _ => (1 : ℝ)) l x = 1 := by
    simp [heatFlow, hl, integral_heatKernel_sub hl]
  simpa only [one_mul, hone] using
    condExp_spatialTest_of_heat F s hu hv hvm hv₀ hl hcond measurable_const
      (fun _ => abs_one.le)

end SBM
