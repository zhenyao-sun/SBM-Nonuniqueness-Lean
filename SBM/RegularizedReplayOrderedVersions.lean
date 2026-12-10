import SBM.RegularizedReplayInitialVersion
import SBM.RegularizedCausalBounds

open MeasureTheory Set Filter

namespace SBM

open private ae_prod_of_ae_section from SBM.RegularizedCausalBounds

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- A predictable pointwise version of a replay field satisfies the
same actual Walsh equation and source identities. -/
theorem RegularizedReplayState.exists_congr_version
    {η : ℝ} {d : BoundedPredictableField F} (U : RegularizedReplayState W η d)
    (v : Field Ω) (hv : Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2))
    (he : ∀ r x, (fun ω => U.field ω r x) =ᵐ[P] fun ω => v ω r x) :
    ∃ V : RegularizedReplayState W η d, V.field = v ∧ V.control = U.control := by
  have hU := U.field_predictable.mono F.predictable_le le_rfl
  have hvM := hv.mono F.predictable_le le_rfl
  have hSame : (fun z : Ω × SpaceTime => U.field z.1 z.2.1 z.2.2) =ᵐ[noiseProductMeasure P]
      fun z => v z.1 z.2.1 z.2.2 :=
    ae_prod_of_ae_section (measurableSet_eq_fun hU hvM) (fun p => he p.1 p.2)
  have hDrift (t x : ℝ) :
      (fun ω => driftConvolution (regularizedDriftSource η U.control U.field) ω t x) =ᵐ[P]
        fun ω => driftConvolution (regularizedDriftSource η U.control v) ω t x := by
    have hE := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hU hvM)).1 hSame
    filter_upwards [hE] with ω hω
    apply integral_congr_ae
    filter_upwards [hω] with p hp
    simp only [regularizedDriftSource, hp]
  have hMild (t : ℝ) (ht : 0 < t) (x : ℝ) : ControlledMildAt W η d U.control v t x := by
    obtain ⟨g, hg, hEval⟩ := U.mild t ht x
    have hVal : g.val =ᵐ[noiseProductMeasure P] regularizedConvolutionIntegrand η v t x := by
      rw [hg]
      filter_upwards [hSame] with p hp
      simp only [regularizedConvolutionIntegrand, hp]
    have hCoeff : Measurable[F.predictable] (fun z : Ω × SpaceTime =>
        regularizedCoeff η (v z.1 z.2.1 z.2.2)) :=
      (Real.continuous_sqrt.measurable.comp ((hv.max measurable_const).add_const η)).sub_const _
    let k : PredictableL2 F :=
      ⟨regularizedConvolutionIntegrand η v t x, (F.predictable_convolutionKernel t x).mul hCoeff,
        (memLp_congr_ae hVal).1 g.squareIntegrable⟩
    have hI : W.walshIntegral.integral k = W.walshIntegral.integral g := by
      simpa only [one_mul, zero_mul, add_zero, one_smul, zero_smul] using
        W.walshIntegral.linear 1 0 g g k (hVal.symm.mono fun _ h => by simp [k, h])
    refine ⟨k, rfl, ?_⟩
    filter_upwards [hEval, he t x, hDrift t x] with ω hU hE hS
    rwa [hI, ← hE, ← hS]
  let V : RegularizedReplayState W η d :=
    { control := U.control
      field := v
      bound := U.bound
      bound_nonneg := U.bound_nonneg
      control_bound := U.control_bound
      control_predictable := U.control_predictable
      field_predictable := hv
      moments := fun T => by
        obtain ⟨B, hB, hM⟩ := U.moments T
        refine ⟨B, hB, fun p hp => ?_⟩
        have hSq : (fun ω => U.field ω p.1 p.2 ^ 2) =ᵐ[P] fun ω => v ω p.1 p.2 ^ 2 :=
          (he p.1 p.2).mono fun _ h => congrArg (fun y : ℝ => y ^ 2) h
        exact ⟨(hM p hp).1.congr hSq, (integral_congr_ae hSq.symm).trans_le (hM p hp).2⟩
      mild := hMild }
  exact ⟨V, rfl, rfl⟩

/-- Pointwise almost-sure nonnegativity gives a nonnegative predictable
replay version. Clipping changes no specified positive-time observation. -/
theorem RegularizedReplayState.exists_nonnegative_version
    {η : ℝ} {d : BoundedPredictableField F} (U : RegularizedReplayState W η d)
    (hPos : ∀ t > 0, ∀ x, ∀ᵐ ω ∂P, 0 ≤ U.field ω t x) :
    ∃ V : RegularizedReplayState W η d, V.control = U.control ∧
      (∀ ω t x, 0 < t → 0 ≤ V.field ω t x) ∧
      ∀ t > 0, ∀ x, (fun ω => U.field ω t x) =ᵐ[P] fun ω => V.field ω t x := by
  let v : Field Ω := fun ω t x => if t ≤ 0 then U.field ω t x else max 0 (U.field ω t x)
  have hp : Measurable[F.predictable] (fun z : Ω × SpaceTime => v z.1 z.2.1 z.2.2) :=
    Measurable.ite (F.predictable_throughStoppingTime (isStoppingTime_const F.filtration (0 : ℝ))
      (fun _ => le_rfl)) U.field_predictable (measurable_const.max U.field_predictable)
  have he (t x : ℝ) : (fun ω => U.field ω t x) =ᵐ[P] fun ω => v ω t x := by
    rcases le_or_gt t 0 with ht | ht
    · exact ae_of_all _ fun ω => by simp [v, ht]
    · exact (hPos t ht x).mono fun ω h => by simp [v, ht.not_ge, max_eq_right h]
  obtain ⟨V, hV, hc⟩ := U.exists_congr_version v hp he
  refine ⟨V, hc, fun ω t x ht => ?_, fun t _ x => by rw [hV]; exact he t x⟩
  rw [hV]
  simpa only [v, if_neg ht.not_ge] using (le_max_left 0 (U.field ω t x))


/-- Two nonnegative replays with pointwise almost-sure order on a
time slab admit predictable versions ordered at every observation
there. The given controls are retained. -/
theorem RegularizedReplayState.exists_ordered_nonnegative_versions
    {η a T : ℝ} {d e : BoundedPredictableField F}
    (U : RegularizedReplayState W η d) (V : RegularizedReplayState W η e)
    (hU : ∀ t > 0, ∀ x, ∀ᵐ ω ∂P, 0 ≤ U.field ω t x)
    (hV : ∀ t > 0, ∀ x, ∀ᵐ ω ∂P, 0 ≤ V.field ω t x)
    (hOrder : ∀ t ∈ Icc a T, 0 < t → ∀ x, (fun ω => V.field ω t x) ≤ᵐ[P] fun ω => U.field ω t x) :
    ∃ (U' : RegularizedReplayState W η d) (V' : RegularizedReplayState W η e),
      U'.control = U.control ∧ V'.control = V.control ∧
      (∀ ω t x, 0 < t → 0 ≤ U'.field ω t x ∧ 0 ≤ V'.field ω t x) ∧
      (∀ ω t x, t ∈ Icc a T → 0 < t → V'.field ω t x ≤ U'.field ω t x) ∧
      ∀ t > 0, ∀ x, ∀ᵐ ω ∂P, U'.field ω t x = U.field ω t x ∧ V'.field ω t x = V.field ω t x := by
  obtain ⟨X, hXc, hX, hXe⟩ := U.exists_nonnegative_version hU
  obtain ⟨Y, hYc, hY, hYe⟩ := V.exists_nonnegative_version hV
  let J := {t : ℝ | t ∈ Icc a T ∧ 0 < t}
  let u : Field Ω := fun ω t x => if t ∈ J then max (X.field ω t x) (Y.field ω t x) else X.field ω t x
  have hSet : MeasurableSet[F.predictable] {z : Ω × SpaceTime | z.2.1 ∈ J} := by
    convert F.predictable_spaceTime
      ((measurableSet_Icc.inter measurableSet_Ioi).prod MeasurableSet.univ :
        MeasurableSet ((Icc a T ∩ Ioi (0 : ℝ)) ×ˢ (univ : Set ℝ))) using 1
    ext z
    change z.2.1 ∈ J ↔ 0 < z.2.1 ∧ z.2 ∈ (Icc a T ∩ Ioi (0 : ℝ)) ×ˢ (univ : Set ℝ)
    simp [J, and_assoc, and_left_comm]
  have hp : Measurable[F.predictable] (fun z : Ω × SpaceTime => u z.1 z.2.1 z.2.2) :=
    Measurable.ite hSet (X.field_predictable.max Y.field_predictable) X.field_predictable
  have he (t x : ℝ) : (fun ω => X.field ω t x) =ᵐ[P] fun ω => u ω t x := by
    by_cases ht : t ∈ J
    · filter_upwards [hXe t ht.2 x, hYe t ht.2 x, hOrder t ht.1 ht.2 x] with ω hx hy hxy
      have h : Y.field ω t x ≤ X.field ω t x := hy.symm.le.trans (hxy.trans hx.le)
      simp [u, ht, max_eq_left h]
    · exact ae_of_all _ fun ω => by simp [u, ht]
  obtain ⟨Z, hZ, hZc⟩ := X.exists_congr_version u hp he
  refine ⟨Z, Y, hZc.trans hXc, hYc, ?_, ?_, ?_⟩
  · intro ω t x ht
    refine ⟨(hX ω t x ht).trans ?_, hY ω t x ht⟩
    rw [hZ]
    by_cases hi : t ∈ J <;> simp [u, hi]
  · intro ω t x ht hpos
    rw [hZ]
    simpa only [u, if_pos (show t ∈ J from ⟨ht, hpos⟩)] using le_max_right (X.field ω t x) (Y.field ω t x)
  · intro t ht x
    filter_upwards [he t x, hXe t ht x, hYe t ht x] with ω hz hx hy
    exact ⟨(congrFun (congrFun (congrFun hZ ω) t) x).trans (hz.symm.trans hx.symm), hy.symm⟩

end SBM
