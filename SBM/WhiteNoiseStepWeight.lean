import SBM.WhiteNoiseSpatialWeight
import Mathlib.Probability.HasLaw

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped BigOperators ENNReal

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P}

omit [IsProbabilityMeasure P] in
/-- Changing a random variable on a null set preserves independence
of its generated events from the given filtration at a fixed time. -/
theorem indep_comap_of_ae_eq {s : ℝ} {X Y : Ω → ℝ}
    (hI : Indep ((borel ℝ).comap Y) (F.filtration s) P) (hXY : X =ᵐ[P] Y) :
    Indep ((borel ℝ).comap X) (F.filtration s) P := by
  rw [Indep_iff]
  intro B A hB hA
  obtain ⟨D, hD, rfl⟩ := measurableSet_comap.mp hB
  have hpre := hXY.preimage D
  calc
    _ = P (Y ⁻¹' D ∩ A) := measure_congr (hpre.inter (EventuallyEq.refl _ A))
    _ = P (Y ⁻¹' D) * P A :=
      (Indep_iff _ _ _).mp hI _ A (measurableSet_comap.mpr ⟨D, hD, rfl⟩) hA
    _ = _ := congrArg (fun p => p * P A) (measure_congr hpre.symm)

/-- A deterministic finite rectangle sum integrates to the corresponding
linear combination of white-noise coordinates. -/
theorem WhiteNoise.walshIntegral_ae_finite_rectangle_sum (W : WhiteNoise F)
    {ι : Type*} (I : Finset ι) (R : ι → Rectangle) (a : ι → ℝ) (g : PredictableL2 F)
    (hg : ∀ z, g.val z = ∑ i ∈ I, (R i).region.indicator (fun _ => a i) z.2) :
    (W.walshIntegral.integral g : Ω → ℝ) =ᵐ[P] fun ω => ∑ i ∈ I, a i * W.value (R i) ω := by
  classical
  induction I using Finset.induction_on generalizing g with
  | empty =>
    have hz : W.walshIntegral.integral g = 0 := by
      simpa using W.walshIntegral.linear 0 0 g g g (ae_of_all _ fun z => by simp [hg z])
    rw [hz]
    simpa only [Finset.sum_empty] using Lp.coeFn_zero ℝ 2 P
  | @insert i I hi ih =>
    let e : PredictableL2 F := PredictableL2.elementary (R i) univ MeasurableSet.univ
    let k : PredictableL2 F :=
      ⟨fun z => g.val z - a i * e.val z, g.predictable.sub (e.predictable.const_mul _),
        g.squareIntegrable.sub (e.squareIntegrable.const_mul _)⟩
    have he (z : Ω × SpaceTime) :
        a i * e.val z = (R i).region.indicator (fun _ => a i) z.2 := by
      by_cases hz : z.2 ∈ (R i).region <;> simp [e, PredictableL2.elementary, Set.indicator, hz]
    have hk (z : Ω × SpaceTime) :
        k.val z = ∑ j ∈ I, (R j).region.indicator (fun _ => a j) z.2 := by
      change g.val z - a i * e.val z = _
      rw [hg z, Finset.sum_insert hi, he, add_sub_cancel_left]
    have hI := ih k hk
    have heI : (W.walshIntegral.integral e : Ω → ℝ) =ᵐ[P] W.value (R i) := by
      simpa only [Set.indicator_univ] using
        W.walshIntegral.integral_elementary (R i) univ MeasurableSet.univ
    have hsplit : W.walshIntegral.integral g =
        a i • W.walshIntegral.integral e + W.walshIntegral.integral k := by
      simpa using W.walshIntegral.linear (a i) 1 e k g (ae_of_all _ fun z => by
        change g.val z = a i * e.val z + 1 * (g.val z - a i * e.val z)
        ring)
    rw [hsplit]
    filter_upwards [hI, heI, Lp.coeFn_add (a i • W.walshIntegral.integral e)
      (W.walshIntegral.integral k), Lp.coeFn_smul (a i) (W.walshIntegral.integral e)]
      with ω hIω heω hplus hmul
    rw [hplus, Pi.add_apply, hmul, Pi.smul_apply, smul_eq_mul, heω, Finset.sum_insert hi]
    have hIω' : W.walshIntegral.integral k ω = ∑ j ∈ I, a j * W.value (R j) ω := hIω
    rw [hIω']

/-- The weighted Walsh increment for a finite spatial step function is
Gaussian and independent of the filtration at the left endpoint. -/
theorem WhiteNoise.spatialStepWeight_law_indep (W : WhiteNoise F) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) (A : Fin n → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, volume (A i) < ∞) (a : Fin n → ℝ)
    {w : ℝ → ℝ} (hw : Measurable w) (hL : MemLp w 2 volume)
    (hstep : ∀ y, w y = ∑ i, (A i).indicator (fun _ => a i) y) :
    let X : Ω → ℝ := W.walshIntegral.integral (PredictableL2.ofSpatialWeight hs hst hw hL)
    HasLaw X (gaussianReal 0 ((t - s) * (∫ y, w y ^ 2)).toNNReal) P ∧
      Indep ((borel ℝ).comap X) (F.filtration s) P := by
  classical
  let R (i : Fin n) : Rectangle := ⟨s, t, hs, hst, A i, hA i, hfin i⟩
  let g : PredictableL2 F := PredictableL2.ofSpatialWeight hs hst hw hL
  let X : Ω → ℝ := W.walshIntegral.integral g
  let V (ω : Ω) (i : Fin n) := W.value (R i) ω
  let L (v : Fin n → ℝ) := ∑ i, a i * v i
  have hsp (p : SpaceTime) : spatialWeightIntegrand w s t p =
      ∑ i, (R i).region.indicator (fun _ => a i) p := by
    by_cases hp : p.1 ∈ Ioc s t
    · simpa [spatialWeightIntegrand, Set.indicator, hp, R, Rectangle.region] using hstep p.2
    · simp [spatialWeightIntegrand, Set.indicator, hp, R, Rectangle.region]
  have hX : X =ᵐ[P] L ∘ V :=
    W.walshIntegral_ae_finite_rectangle_sum Finset.univ R a g (fun z => hsp z.2)
  have hLmeas : Measurable L :=
    Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  have hvar : (∑ i, ∑ j, a i * a j * rectangleCovariance (R i) (R j)) =
      (t - s) * ∫ y, w y ^ 2 := by
    rw [rectangleCovariance_quadratic_eq_integral]
    simpa only [← hsp] using integral_sq_spatialWeightIntegrand (w := w) hs hst
  refine ⟨⟨(Lp.aestronglyMeasurable _).aemeasurable, (Measure.map_congr hX).trans ?_⟩, ?_⟩
  · simpa only [L, V, Function.comp_apply, ← hvar] using W.gaussian n R a
  · have hVm : Measurable[MeasurableSpace.comap V inferInstance] V := Measurable.of_comap_le le_rfl
    have hI : Indep ((borel ℝ).comap (L ∘ V)) (F.filtration s) P :=
      indep_of_indep_of_le_left (W.independentFuture s hs n R (fun _ => le_rfl)).symm
        (hLmeas.comp hVm).comap_le
    exact indep_comap_of_ae_eq hI hX

end SBM
