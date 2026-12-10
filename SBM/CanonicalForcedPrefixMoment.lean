import SBM.CanonicalSelectedPrefixLaw
import SBM.SelectedScreenLikelihoodTransfer

open MeasureTheory ProbabilityTheory Set Filter
open SBM.SelectionSignProjection SBM.SelectionSignLaw SBM.SelectionInitialScreens
open scoped ENNReal

namespace SBM

variable {Ω Base : Type} [MeasurableSpace Ω] [MeasurableSpace Base]
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : StochasticBasis Ω P}
variable {W : WhiteNoise F} {μ : Measure Base} [IsProbabilityMeasure μ]
variable {η m D : ℝ} {u : Field Ω} {w : ℝ → ℝ} {n : ℕ}
variable {A : ℕ → Set Ω} {X : ℕ → Ω → ℝ}
variable {select : Signs n → Fin n → Set Base} {center : Signs n → Fin n → Base → ℝ}
variable {field control : Signs n → Field Base}

set_option maxHeartbeats 2000000 in
/-- A forced sign preserves the selected probability and inherits the
reference prefix moment with the uniform single-slot factor `3/2`. -/
theorem RegularizedCanonicalSlotAlignment.forced_selected_prefix_moment
    (J : RegularizedCanonicalSlotAlignment W μ η m D u w n A X select center field control)
    (i : Fin n) (b : Bool) (N : ℕ) (α : ℝ) {t : ℝ} (ht : 0 < t)
    (hSelect : ∀ e, MeasurableSet (select e i))
    (hA : MeasurableSet[F.filtration (sourceGridClock m i)] (A i)) (hAP : P (A i) ≠ 0)
    (hCenter : ∀ e, Measurable (center e i)) (hX : Measurable (X i))
    (hU : Measurable (fun z : Ω × ℝ => u z.1 t z.2))
    (hField : ∀ e, Measurable (fun z : Base × ℝ => field e z.1 t z.2)) :
    let Q := (fairSigns n).prod μ
    let gate := {z : Signs n × Base | z.2 ∈ select (forceSign z.1 i b) i}
    let Y (z : Signs n × Base) := prefixScreen N
      (fun j => fieldDyadicScreen α (center (forceSign z.1 i b) i z.2) j (field (forceSign z.1 i b) z.2 t))
    let V (ω : Ω) := prefixScreen N (fun j => fieldDyadicScreen α (X i ω) j (u ω t))
    Integrable V P[|A i] → 0 ≤ᵐ[P[|A i]] V →
    Q gate = P (A i) ∧ Integrable Y Q[|gate] ∧
      (∫ z, Y z ∂Q[|gate]) ≤ (3 / 2) * ∫ ω, V ω ∂P[|A i] := by
  intro Q gate Y V hI hV₀
  let L : Ω → ℝ := fun ω => max (J.likelihood i b ω) 0
  let P' := likelihoodMeasure P (J.likelihood i b)
  have hLn (ω : Ω) : 0 ≤ L ω := le_max_right _ _
  have hB : ∀ᵐ ω ∂P, L ω ≤ (3 / 2 : ℝ) := (J.likelihood_bound i b).mono fun _ h =>
    max_le h.2 (by norm_num)
  have hEq : L =ᵐ[P] J.likelihood i b := (J.likelihood_bound i b).mono fun _ h =>
    max_eq_left ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans h.1)
  have hDensityEq : likelihoodMeasure P L = P' :=
    withDensity_congr_ae (hEq.fun_comp ENNReal.ofReal)
  have hA' := F.filtration.le _ _ hA
  have hLm : Measurable L :=
    ((J.likelihood_measurable i b).mono (F.filtration.le _) le_rfl).max measurable_const
  have hLi : Integrable L P :=
    (MemLp.of_bound (p := 1) hLm.aestronglyMeasurable (3 / 2)
      (hB.mono fun ω hw => (Real.norm_of_nonneg (hLn ω)).trans_le hw)).integrable le_rfl
  have hStart : P[L | F.filtration (sourceGridClock m i)] =ᵐ[P] 1 :=
    (condExp_congr_ae hEq).trans (J.likelihood_start i b)
  have hMean : (∫ ω, L ω ∂P) = 1 := by
    rw [← integral_condExp (F.filtration.le (sourceGridClock m i)), integral_congr_ae hStart]
    simp
  have hTrim := likelihoodMeasure_trim_eq_of_condExp_one F.filtration (sourceGridClock m i)
    hLm hLi hLn hMean hStart.symm
  have hP' : P' (A i) = P (A i) := by
    have hh := congrArg (fun R : @Measure Ω (F.filtration (sourceGridClock m i)) => R (A i)) hTrim
    simpa only [hDensityEq, trim_measurableSet_eq _ hA] using hh
  have hGate : MeasurableSet gate := by
    have he : gate = ⋃ e : Signs n, ({e} : Set (Signs n)) ×ˢ select (forceSign e i b) i := by
      ext z
      simp [gate, mem_prod]
    rw [he]
    exact MeasurableSet.iUnion fun e => (measurableSet_singleton e).prod (hSelect (forceSign e i b))
  have hLaw₁ := J.forced_selected_integral i b hSelect hA'
    (fun _ _ => 1) (fun _ => measurable_const) (fun _ => 1) measurable_const
    (fun _ _ => ae_of_all _ fun _ _ => rfl)
  have hGateEq : Q gate = P (A i) := by
    haveI : IsProbabilityMeasure P' := hDensityEq ▸ likelihoodMeasure_isProbability hLi (ae_of_all _ hLn) hMean
    have hEq : Q.real gate = P'.real (A i) := by
      simpa only [setIntegral_const, smul_eq_mul, mul_one] using hLaw₁
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q _) (measure_ne_top P' _)).1 hEq |>.trans hP'
  have hYm : Measurable Y := measurable_from_prod_countable_right fun e =>
    measurable_fieldDyadicPrefix N α (hCenter (forceSign e i b)) (hField (forceSign e i b))
  have hVm : Measurable V := measurable_fieldDyadicPrefix N α hX hU
  have hLaw : Q.map (gate.indicator Y) = P'.map ((A i).indicator V) := by
    have he : gate.indicator Y = fun z : Signs n × Base =>
        (select (forceSign z.1 i b) i).indicator
          (fun a => prefixScreen N (fun j => fieldDyadicScreen α
            (center (forceSign z.1 i b) i a) j (field (forceSign z.1 i b) a t))) z.2 := by
      funext z
      by_cases h : z.2 ∈ select (forceSign z.1 i b) i <;> simp [gate, Y, h]
    rw [he]
    exact J.forced_selected_prefix_law i b N α ht hSelect hA' hCenter hX hU hField
  have hTilt : Integrable V P'[|A i] ∧
      (∫ ω, V ω ∂P'[|A i]) ≤ (3 / 2) * ∫ ω, V ω ∂P[|A i] := by
    rw [← hDensityEq]
    exact selected_likelihood_moment_le F.filtration hA hLm hLi hLn hStart
      (by norm_num : 0 ≤ (3 / 2 : ℝ)) hB hI hV₀
  have hWeight (R : Measure Ω) (h : R (A i) ≠ 0) (hFin : R (A i) ≠ ∞) :
      R (A i) • R[|A i] = R.restrict (A i) := by
    change R (A i) • ((R (A i))⁻¹ • R.restrict (A i)) = _
    rw [smul_smul, ENNReal.mul_inv_cancel h hFin, one_smul]
  have hR : IntegrableOn V (A i) P' := by
    unfold IntegrableOn
    rw [← hWeight P' (hP' ▸ hAP) (hP' ▸ measure_ne_top P _)]
    exact hTilt.1.smul_measure (hP' ▸ measure_ne_top P _)
  have hMapI := (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable
    (hVm.indicator hA').aemeasurable).2 ((integrable_indicator_iff hA').2 hR)
  rw [← hLaw] at hMapI
  have hYi : IntegrableOn Y gate Q := (integrable_indicator_iff hGate).1
    ((integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable (hYm.indicator hGate).aemeasurable).1 hMapI)
  have hIEq : (∫ z in gate, Y z ∂Q) = ∫ ω in A i, V ω ∂P' := by
    rw [← integral_indicator hGate, ← integral_indicator hA']
    calc
      _ = ∫ y : ℝ, y ∂Q.map (gate.indicator Y) :=
        (integral_map (hYm.indicator hGate).aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm
      _ = _ := by
        rw [hLaw]
        exact integral_map (hVm.indicator hA').aemeasurable stronglyMeasurable_id.aestronglyMeasurable
  refine ⟨hGateEq, hYi.smul_measure (ENNReal.inv_ne_top.mpr (hGateEq ▸ hAP)), ?_⟩
  have hNorm : (∫ z, Y z ∂Q[|gate]) = ∫ ω, V ω ∂P'[|A i] := by
    change (∫ z, Y z ∂((Q gate)⁻¹ • Q.restrict gate)) =
      ∫ ω, V ω ∂((P' (A i))⁻¹ • P'.restrict (A i))
    rw [hGateEq, hP', integral_smul_measure, integral_smul_measure, hIEq]
  exact hNorm.trans_le hTilt.2

end SBM
