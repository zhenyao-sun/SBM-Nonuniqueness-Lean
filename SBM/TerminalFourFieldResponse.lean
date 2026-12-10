import SBM.RegularizedTerminalBranchEnvelope
import SBM.RegularizedLaterResponseSource

open MeasureTheory Set Filter
open scoped NNReal
open SBM.SelectionSignProjection SBM.SelectionSignLaw

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

/-- The four fields for the later response, with the specified frozen
pair on the same driving noise. -/
structure TerminalFourFieldResponse (W : WhiteNoise F) (η a T : ℝ) (f : ℝ → ℝ)
    {d : BoundedPredictableField F} (VPlus VMinus : RegularizedReplayState W η d) where
  plus : RegularizedReplayState W η d
  minus : RegularizedReplayState W η d
  upperPlus : Field Ω
  upperMinus : Field Ω
  upperPlus_mild : PrescribedRegularizedMildOn W η T f
    (fun z r x => max (plus.source z r x) (VPlus.source z r x)) upperPlus
  plus_mild : PrescribedRegularizedMildOn W η T f plus.source plus.field
  upperMinus_mild : PrescribedRegularizedMildOn W η T f
    (fun z r x => max (minus.source z r x) (VMinus.source z r x)) upperMinus
  minus_mild : PrescribedRegularizedMildOn W η T f minus.source minus.field
  frozenPlus_mild : PrescribedRegularizedMildOn W η T f VPlus.source VPlus.field
  frozenMinus_mild : PrescribedRegularizedMildOn W η T f VMinus.source VMinus.field
  plus_order : ∀ r ∈ Icc 0 T, ∀ x, ∀ᵐ z ∂P,
    plus.field z r x ≤ upperPlus z r x ∧ VPlus.field z r x ≤ upperPlus z r x
  minus_order : ∀ r ∈ Icc 0 T, ∀ x, ∀ᵐ z ∂P,
    minus.field z r x ≤ upperMinus z r x ∧ VMinus.field z r x ≤ upperMinus z r x
  plus_frozen : ∀ x, ∀ᵐ z ∂P, upperPlus z a x = plus.field z a x
  minus_frozen : ∀ x, ∀ᵐ z ∂P, upperMinus z a x = VMinus.field z a x

namespace TerminalFourFieldResponse

variable {η a T : ℝ} {f : ℝ → ℝ} {d : BoundedPredictableField F}
variable {VPlus VMinus : RegularizedReplayState W η d}

noncomputable def gap (A : TerminalFourFieldResponse W η a T f VPlus VMinus) : Field Ω :=
  fun z r x => (A.upperPlus z r x - A.plus.field z r x) + (A.upperMinus z r x - VMinus.field z r x)

noncomputable def coefficient (A : TerminalFourFieldResponse W η a T f VPlus VMinus) : Field Ω :=
  fun z r x => (regularizedCoeff η (A.upperPlus z r x) - regularizedCoeff η (A.plus.field z r x)) +
    (regularizedCoeff η (A.upperMinus z r x) - regularizedCoeff η (VMinus.field z r x))

noncomputable def source (A : TerminalFourFieldResponse W η a T f VPlus VMinus) : Field Ω :=
  fun z r x => (max (A.plus.source z r x) (VPlus.source z r x) - A.plus.source z r x) +
    (max (A.minus.source z r x) (VMinus.source z r x) - VMinus.source z r x)

theorem gap_zero (A : TerminalFourFieldResponse W η a T f VPlus VMinus) (x : ℝ) :
    ∀ᵐ z ∂P, A.gap z a x = 0 := by
  filter_upwards [A.plus_frozen x, A.minus_frozen x] with z hp hm
  simp [gap, hp, hm]

theorem gap_bounds (A : TerminalFourFieldResponse W η a T f VPlus VMinus)
    (hη : 0 ≤ η) (r : ℝ) (hr : r ∈ Icc 0 T) (x : ℝ) :
    ∀ᵐ z ∂P, 0 ≤ A.gap z r x ∧
      VPlus.field z r x - VMinus.field z r x - A.gap z r x ≤
        A.plus.field z r x - A.minus.field z r x ∧
      0 ≤ A.coefficient z r x ∧ A.coefficient z r x ^ 2 ≤ 2 * A.gap z r x := by
  filter_upwards [A.plus_order r hr x, A.minus_order r hr x] with z hp hm
  exact later_response_envelope_bounds hη hp.2 hp.1 hm.2 hm.1

theorem source_eq_of_frozen (A : TerminalFourFieldResponse W η a T f VPlus VMinus)
    (z : Ω) (r x : ℝ) (hp : VPlus.control z r x = 0) (hm : VMinus.control z r x = 0) :
    A.source z r x = max (-(A.plus.source z r x)) 0 + max (A.minus.source z r x) 0 :=
  later_response_source_eq (by simp [RegularizedReplayState.source, regularizedDriftSource, hp])
    (by simp [RegularizedReplayState.source, regularizedDriftSource, hm])

/-- The four realized sources are jointly integrable with the original
Walsh intensity once the replay controls are supported in a common box. -/
theorem source_integrability (A : TerminalFourFieldResponse W η a T f VPlus VMinus)
    (hη : 0 ≤ η) {H R : ℝ}
    (hP : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-R) R → A.plus.control z r x = 0)
    (hM : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-R) R → A.minus.control z r x = 0)
    (hFP : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-R) R → VPlus.control z r x = 0)
    (hFM : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-R) R → VMinus.control z r x = 0) :
    Integrable (fun z : Ω × SpaceTime => max (A.plus.source z.1 z.2.1 z.2.2)
      (VPlus.source z.1 z.2.1 z.2.2)) (P.prod intensity) ∧
    Integrable (fun z : Ω × SpaceTime => A.plus.source z.1 z.2.1 z.2.2) (P.prod intensity) ∧
    Integrable (fun z : Ω × SpaceTime => max (A.minus.source z.1 z.2.1 z.2.2)
      (VMinus.source z.1 z.2.1 z.2.2)) (P.prod intensity) ∧
    Integrable (fun z : Ω × SpaceTime => VMinus.source z.1 z.2.1 z.2.2) (P.prod intensity) := by
  have hPi := (A.plus.integrableSource_of_support hη hP).1
  have hMi := (A.minus.integrableSource_of_support hη hM).1
  have hFPi := (VPlus.integrableSource_of_support hη hFP).1
  have hFMi := (VMinus.integrableSource_of_support hη hFM).1
  exact ⟨A.plus.integrable_max_source VPlus hPi hFPi, hPi,
    A.minus.integrable_max_source VMinus hMi hFMi, hFMi⟩

/-- Nonnegativity of the terminal and frozen fields gives the
nonnegativity of every component of the response equation. -/
theorem fields_ae_nonnegative (A : TerminalFourFieldResponse W η a T f VPlus VMinus)
    (hP : ∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ z ∂P, 0 ≤ A.plus.field z r x)
    (hM : ∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ z ∂P, 0 ≤ A.minus.field z r x)
    (hF : ∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ z ∂P, 0 ≤ VMinus.field z r x) :
    (∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ z ∂P, 0 ≤ A.upperPlus z r x) ∧
    (∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ z ∂P, 0 ≤ A.plus.field z r x) ∧
    (∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ z ∂P, 0 ≤ A.upperMinus z r x) ∧
    (∀ r ∈ Ioc 0 T, ∀ x, ∀ᵐ z ∂P, 0 ≤ VMinus.field z r x) := by
  refine ⟨fun r hr x => ?_, hP, fun r hr x => ?_, hF⟩
  · filter_upwards [hP r hr x, A.plus_order r (Ioc_subset_Icc_self hr) x] with z hz h
    exact hz.trans h.1
  · filter_upwards [hM r hr x, A.minus_order r (Ioc_subset_Icc_self hr) x] with z hz h
    exact hz.trans h.1

end TerminalFourFieldResponse
end SBM

namespace SBM.RegularizedFiniteReplayHistory

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η m D RX : ℝ} {hm : 0 < m} {w : ℝ → ℝ}
variable {n : ℕ} {hw : Measurable w} {hunit : (∫ y, w y ^ 2) = 1}
variable {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)

local notation "d" => BoundedPredictableField.freeHeat f hf.continuous.measurable hB
local notation "F'" => F.withAuxiliary (fairSigns n)
local notation "W'" => W.withAuxiliary (fairSigns n)
local notation "Q" => auxiliaryMeasure P (fairSigns n)
local notation "Ω'" => AuxiliarySample P (fairSigns n)
local notation "d'" => BoundedPredictableField.freeHeat (F := F') f hf.continuous.measurable hB

/-- Construct the four-field response against the very same two
frozen branches used to define the good initial event. -/
theorem exists_terminal_four_field_response
    {proposal : ∀ j, RegularizedReplayState W η d → RegularizedReplayProposal F (sourceGridClock m j) RX}
    {U : Signs n → RegularizedReplayState W η d}
    (H : RegularizedFiniteReplayHistory W η m D RX hm d w n hw hunit proposal U)
    (hη : 0 < η) (i : Fin n) {a T : ℝ} (ha : 0 < a) (haT : a ≤ T)
    (haEq : a = sourceGridClock m (i.val+1))
    (V : Bool → RegularizedReplayState W' η d')
    (hV₀ : ∀ b z x, (V b).field z 0 x = f x)
    (hV : ∀ b r, 0 < r → ∀ x, ∀ᵐ z ∂Q, (V b).field z r x =
      (H.state (forceSign z.2 i b) (i.val+1)).field z.1 r x)
    (hVc : ∀ b (z : Ω') r x, 0 < r → (V b).control z r x =
      (H.state (forceSign z.2 i b) (i.val+1)).control z.1 r x) :
    ∃ A : TerminalFourFieldResponse W' η a T f (V true) (V false),
      (∀ (z : Ω') r x, 0 < r →
        A.plus.field z r x = (U (forceSign z.2 i true)).field z.1 r x ∧
        A.plus.control z r x = (U (forceSign z.2 i true)).control z.1 r x) ∧
      (∀ (z : Ω') r x, 0 < r →
        A.minus.field z r x = (U (forceSign z.2 i false)).field z.1 r x ∧
        A.minus.control z r x = (U (forceSign z.2 i false)).control z.1 r x) := by
  obtain ⟨Xt, Xh, hXt, hX₀, hXm, hXord, hXa⟩ := H.exists_terminal_branch_envelope hf hB
    hη i true ha haT haEq (V true) (hV₀ true) (hV true) (hVc true)
  obtain ⟨Yt, Yh, hYt, hY₀, hYm, hYord, hYa⟩ := H.exists_terminal_branch_envelope hf hB
    hη i false ha haT haEq (V false) (hV₀ false) (hV false) (hVc false)
  let A : TerminalFourFieldResponse W' η a T f (V true) (V false) :=
    { plus := Xt
      minus := Yt
      upperPlus := Xh
      upperMinus := Yh
      upperPlus_mild := hXm
      plus_mild := Xt.prescribedMildOn hf.continuous.measurable hB
        (fun x => ae_of_all _ fun z => hX₀ z x)
      upperMinus_mild := hYm
      minus_mild := Yt.prescribedMildOn hf.continuous.measurable hB
        (fun x => ae_of_all _ fun z => hY₀ z x)
      frozenPlus_mild := (V true).prescribedMildOn hf.continuous.measurable hB
        (fun x => ae_of_all _ fun z => hV₀ true z x)
      frozenMinus_mild := (V false).prescribedMildOn hf.continuous.measurable hB
        (fun x => ae_of_all _ fun z => hV₀ false z x)
      plus_order := hXord
      minus_order := hYord
      plus_frozen := fun x => (hXa a ⟨ha.le, le_rfl⟩ x).mono fun _ h => h.1
      minus_frozen := fun x => (hYa a ⟨ha.le, le_rfl⟩ x).mono fun _ h => h.2 }
  exact ⟨A, hXt, hYt⟩

end SBM.RegularizedFiniteReplayHistory
