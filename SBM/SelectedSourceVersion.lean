import SBM.SelectionSourceMacrobox
import SBM.Statement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set Filter
open SBM.SelectionSourceBudget SBM.SelectionSourceMacrobox
open scoped ENNReal

namespace SBM

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]

/-- Fixed-point versions agree in the signed source integral after
random translation and parabolic rescaling. The spatial affine map
preserves null sets for every value of the center. -/
theorem rescaledField_ae_eq_on_sourceMeasure
    {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) {w : ℝ → ℝ}
    (hw : Integrable w) (hw₀ : ∀ y, 0 ≤ w y) {X : Ω → ℝ} (hX : Measurable X)
    (V U : Ω → SpaceTime → ℝ)
    (hV : Measurable (Function.uncurry V)) (hU : Measurable (Function.uncurry U))
    (he : ∀ t > 0, ∀ x, (fun ω => V ω (t,x)) =ᵐ[Q] fun ω => U ω (t,x)) :
    (fun z : Ω × SpaceTime => rescaledField m s (X z.1) (V z.1) z.2.1 z.2.2)
      =ᵐ[Q.prod (sourceMeasure w)]
    fun z => rescaledField m s (X z.1) (U z.1) z.2.1 z.2.2 := by
  let ν := volume.withDensity fun y => ENNReal.ofReal (w y)
  letI := sourceMeasure_finite hw hw₀
  haveI : IsFiniteMeasure ν := by
    constructor
    change (volume.withDensity fun y => ENNReal.ofReal (w y)) univ < ⊤
    rw [spatial_weight_mass hw hw₀ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  let rmap (z : Ω × SpaceTime) := (z.1, s+m*z.2.1, X z.1+Real.sqrt m*z.2.2)
  have hrmap : Measurable rmap := measurable_fst.prodMk
    ((measurable_const (a := s) |>.add (measurable_snd.fst.const_mul m)).prodMk
      ((hX.comp measurable_fst).add (measurable_snd.snd.const_mul (Real.sqrt m))))
  have hr :
      MeasurableSet {z : Ω × SpaceTime | V z.1 (s+m*z.2.1, X z.1+Real.sqrt m*z.2.2) =
        U z.1 (s+m*z.2.1, X z.1+Real.sqrt m*z.2.2)} :=
    measurableSet_eq_fun (hV.comp hrmap) (hU.comp hrmap)
  have ha (r : ℝ) (hr' : r ∈ Ioc (0 : ℝ) 1) :
      ∀ᵐ y ∂ν, ∀ᵐ ω ∂Q, V ω (s+m*r,X ω+Real.sqrt m*y) = U ω (s+m*r,X ω+Real.sqrt m*y) := by
    let t := s+m*r
    have ht : 0 < t := add_pos_of_nonneg_of_pos hs (mul_pos hm hr'.1)
    have hArg : Measurable (fun p : Ω × ℝ => (p.1, t, p.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    have hM : MeasurableSet {p : Ω × ℝ | V p.1 (t,p.2) = U p.1 (t,p.2)} :=
      measurableSet_eq_fun (hV.comp hArg) (hU.comp hArg)
    have hPlain : ∀ᵐ ω ∂Q, ∀ᵐ x : ℝ, V ω (t,x) = U ω (t,x) := by
      rw [Measure.ae_ae_comm hM]
      exact ae_of_all _ (he t ht)
    have hAffine : ∀ᵐ ω ∂Q, ∀ᵐ y ∂ν,
        V ω (t,X ω+Real.sqrt m*y) = U ω (t,X ω+Real.sqrt m*y) := by
      filter_upwards [hPlain] with ω hω
      have hScale : Measure.QuasiMeasurePreserving (fun y : ℝ => Real.sqrt m*y) volume volume :=
        Measure.quasiMeasurePreserving_smul volume (Real.sqrt_pos.mpr hm).ne'
      have hShift := (measurePreserving_add_left volume (X ω)).quasiMeasurePreserving
      exact (withDensity_absolutelyContinuous _ _).ae_le ((hShift.comp hScale).ae hω)
    have hMeas : MeasurableSet {p : Ω × ℝ |
        V p.1 (s+m*r,X p.1+Real.sqrt m*p.2) = U p.1 (s+m*r,X p.1+Real.sqrt m*p.2)} :=
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) hr
    exact (Measure.ae_ae_comm hMeas).mp hAffine
  have hMeasSwap : MeasurableSet {p : SpaceTime × Ω |
        V p.2 (s+m*p.1.1,X p.2+Real.sqrt m*p.1.2) =
          U p.2 (s+m*p.1.1,X p.2+Real.sqrt m*p.1.2)} := measurable_swap hr
  let T := volume.restrict (Ioc (0 : ℝ) 1)
  let good (r : ℝ) (p : ℝ × Ω) := V p.2 (s+m*r,X p.2+Real.sqrt m*p.1) =
    U p.2 (s+m*r,X p.2+Real.sqrt m*p.1)
  have hGood : MeasurableSet {z : ℝ × ℝ × Ω | good z.1 z.2} :=
    MeasurableEquiv.prodAssoc.symm.measurable hMeasSwap
  have hNested : ∀ᵐ z ∂T.prod (ν.prod Q), good z.1 z.2 := by
    apply (Measure.ae_prod_iff_ae_ae hGood).2
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr'
    have hM : MeasurableSet {z : ℝ × Ω | good r z} := measurable_prodMk_left hGood
    exact (Measure.ae_prod_iff_ae_ae hM).2 (ha r hr')
  have hAvail : ∀ᵐ z ∂(sourceMeasure w).prod Q,
      V z.2 (s+m*z.1.1,X z.2+Real.sqrt m*z.1.2) =
        U z.2 (s+m*z.1.1,X z.2+Real.sqrt m*z.1.2) := by
    exact (measurePreserving_prodAssoc T ν Q).quasiMeasurePreserving.ae hNested
  have hOut : ∀ᵐ z ∂Q.prod (sourceMeasure w),
      V z.1 (s+m*z.2.1,X z.1+Real.sqrt m*z.2.2) =
        U z.1 (s+m*z.2.1,X z.1+Real.sqrt m*z.2.2) := by
    exact (Measure.measurePreserving_swap (μ := Q) (ν := sourceMeasure w)).quasiMeasurePreserving.ae hAvail
  exact hOut.mono fun _ h => congrArg (fun x => x / Real.sqrt m) h

end SBM
