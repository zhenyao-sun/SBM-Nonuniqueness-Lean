import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace SBM

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
variable {F : Filtration ℝ m}

/-- Doob's maximal inequality on a finite set of deterministic times below
a common terminal time. -/
theorem doob_finiteGrid {X : ℝ → Ω → ℝ} (hX : Submartingale X F P)
    (hNN : 0 ≤ X) (S : Finset ℝ) (T : ℝ) (hS : ∀ t ∈ S, t ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ t ∈ S, (ε : ℝ) ≤ X t ω} ≤
      ENNReal.ofReal (∫ ω, X T ω ∂P) := by
  let rank := S.orderEmbOfFin (k := S.card) rfl
  let τ (n : ℕ) : ℝ := if h : n < S.card then rank ⟨n, h⟩ else T
  have hmono : Monotone τ := by
    intro i j hij
    by_cases hj : j < S.card
    · have hi := hij.trans_lt hj
      simp only [τ, dif_pos hi, dif_pos hj]
      exact rank.monotone hij
    · rw [show τ j = T from dif_neg hj]
      by_cases hi : i < S.card
      · simp only [τ, dif_pos hi]
        exact hS _ (S.orderEmbOfFin_mem rfl ⟨i, hi⟩)
      · simp [τ, hi]
  let G : Filtration ℕ m :=
    { seq := fun n => F (τ n)
      mono' := fun _ _ hij => F.mono (hmono hij)
      le' := fun n => F.le (τ n) }
  let Y : ℕ → Ω → ℝ := X ∘ τ
  have hY : Submartingale Y G P :=
    ⟨fun n => hX.1 (τ n), fun i j h => hX.2.1 (τ i) (τ j) (hmono h),
      fun n => hX.integrable (τ n)⟩
  let B := {ω | (ε : ℝ) ≤ (Finset.range (S.card + 1)).sup'
    Finset.nonempty_range_add_one fun k => Y k ω}
  have hB : {ω | ∃ t ∈ S, (ε : ℝ) ≤ X t ω} ⊆ B := by
    rintro ω ⟨t, ht, hε⟩
    have ht' : t ∈ range rank := by rwa [S.range_orderEmbOfFin]
    obtain ⟨i, rfl⟩ := ht'
    have hi : i.val ∈ Finset.range (S.card + 1) :=
      Finset.mem_range.mpr (i.isLt.trans (Nat.lt_succ_self _))
    have hτ : τ i.val = rank i := dif_pos i.isLt
    change (ε : ℝ) ≤ (Finset.range (S.card + 1)).sup'
      Finset.nonempty_range_add_one (fun k => Y k ω)
    refine hε.trans ?_
    rw [← hτ]
    exact Finset.le_sup' (fun k => Y k ω) hi
  have hEnd : Y S.card = X T := by simp [Y, τ]
  have hNonneg : 0 ≤ Y := fun n => hNN (τ n)
  calc
    _ ≤ (ε : ℝ≥0∞) * P B := mul_le_mul_left' (measure_mono hB) _
    _ ≤ ENNReal.ofReal (∫ ω in B, Y S.card ω ∂P) := by
      simpa only [ENNReal.smul_def] using maximal_ineq hY hNonneg (ε := ε) S.card
    _ ≤ _ := by
      rw [hEnd]
      exact ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hX.integrable T)
        (ae_of_all _ (hNN T)))

/-- Doob's maximal bound on an enumerated countable set of times. -/
theorem doob_countableGrid {X : ℝ → Ω → ℝ} (hX : Submartingale X F P)
    (hNN : 0 ≤ X) (q : ℕ → ℝ) (T : ℝ) (hq : ∀ i, q i ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ n, (ε : ℝ) ≤ X (q n) ω} ≤
      ENNReal.ofReal (∫ ω, X T ω ∂P) := by
  classical
  let S (n : ℕ) := (Finset.range n).image q
  let E (n : ℕ) := {ω | ∃ t ∈ S n, (ε : ℝ) ≤ X t ω}
  have hmono : Monotone E := by
    intro i j hij ω hω
    obtain ⟨t, ht, hε⟩ := hω
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨q k, Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hij), rfl⟩, hε⟩
  have hUnion : (⋃ n, E n) = {ω | ∃ n, (ε : ℝ) ≤ X (q n) ω} := by
    ext ω
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨n, t, ht, hε⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨k, hε⟩
    · rintro ⟨k, hε⟩
      exact ⟨k + 1, q k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩, hε⟩
  rw [← hUnion, hmono.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun n => doob_finiteGrid hX hNN (S n) T ?_ ε
  intro t ht
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
  exact hq k

omit [IsFiniteMeasure P] in
private theorem abs_condExp_le (f : Ω → ℝ) (hf : Integrable f P)
    (G : MeasurableSpace Ω) :
    (fun ω => |P[f | G] ω|) ≤ᵐ[P] P[(fun ω => |f ω|) | G] := by
  have hpos := condExp_mono hf hf.abs (ae_of_all _ (fun ω => le_abs_self (f ω))) (m := G)
  have hneg := condExp_mono hf.neg hf.abs (ae_of_all _ (fun ω => neg_le_abs (f ω))) (m := G)
  filter_upwards [hpos, hneg, condExp_neg f G] with ω h₁ h₂ h₃
  change P[f | G] ω ≤ P[(fun ω => |f ω|) | G] ω at h₁
  change P[-f | G] ω ≤ P[(fun ω => |f ω|) | G] ω at h₂
  rw [h₃] at h₂
  change -P[f | G] ω ≤ _ at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

omit [IsFiniteMeasure P] in
/-- Taking absolute values makes a real martingale a nonnegative submartingale. -/
theorem abs_submartingale_of_martingale {X : ℝ → Ω → ℝ} (hX : Martingale X F P) :
    Submartingale (fun t ω => |X t ω|) F P := by
  refine ⟨fun t => by simpa only [Real.norm_eq_abs] using (hX.1 t).norm,
    ?_, fun t => (hX.integrable t).abs⟩
  intro s t hst
  filter_upwards [hX.2 s t hst, abs_condExp_le (X t) (hX.integrable t) (F s)]
    with ω hω h
  rwa [hω] at h

/-- On a countable grid, the conditional-expectation martingale is
controlled by the first absolute moment of its terminal variable. -/
theorem doob_condExp_countableGrid [SigmaFiniteFiltration P F]
    (u : Ω → ℝ) (hu : Integrable u P) (q : ℕ → ℝ) (T : ℝ)
    (hq : ∀ i, q i ≤ T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | ∃ n, (ε : ℝ) ≤ |P[u | F (q n)] ω|} ≤
      ENNReal.ofReal (∫ ω, |u ω| ∂P) := by
  have hMart := martingale_condExp u F P
  have hBound := doob_countableGrid (abs_submartingale_of_martingale hMart)
    (fun _ ω => abs_nonneg _) q T hq ε
  refine hBound.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← integral_condExp (m := F T) (f := fun ω => |u ω|) (F.le T)]
  exact integral_mono_ae integrable_condExp.abs integrable_condExp (abs_condExp_le u hu (F T))

end SBM
