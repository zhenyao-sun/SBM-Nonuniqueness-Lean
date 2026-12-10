import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Module
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

open Finset
open scoped BigOperators

namespace SBM.SelectionSignProjection

/-- The coordinates of the sign cube are ordered by proposal time. -/
abbrev Signs (n : ℕ) := Fin n → Bool

/-- The uniform finite-sign average. -/
noncomputable def signMean {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (f : Signs n → E) : E :=
  ((2 : ℝ) ^ n)⁻¹ • ∑ s, f s

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem signMean_zero_dim (f : Signs 0 → E) (s : Signs 0) : signMean f = f s := by
  haveI : Unique (Signs 0) := ⟨⟨s⟩, fun t => funext fun i => Fin.elim0 i⟩
  simp [signMean]
  exact congrArg f (Subsingleton.elim _ _)

theorem signMean_const {n : ℕ} (v : E) : signMean (fun _ : Signs n => v) = v := by
  simp only [signMean, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat, smul_smul,
    inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0), one_smul]

theorem signMean_add {n : ℕ} (f g : Signs n → E) :
    signMean (fun s => f s + g s) = signMean f + signMean g := by
  simp only [signMean, sum_add_distrib, smul_add]

theorem signMean_sub {n : ℕ} (f g : Signs n → E) :
    signMean (fun s => f s - g s) = signMean f - signMean g := by
  simp only [signMean, sum_sub_distrib, smul_sub]

theorem signMean_linear {E' : Type*} [AddCommGroup E'] [Module ℝ E'] {n : ℕ}
    (L : E →ₗ[ℝ] E') (f : Signs n → E) :
    signMean (fun s => L (f s)) = L (signMean f) := by
  simp only [signMean, map_sum, map_smul]

theorem signMean_smul {n : ℕ} (c : ℝ) (f : Signs n → E) :
    signMean (fun s => c • f s) = c • signMean f := by
  simp only [signMean, ← smul_sum, smul_smul, mul_comm]

theorem signMean_succ {n : ℕ} (f : Signs (n + 1) → E) :
    signMean f = (1 / 2 : ℝ) •
      (signMean (fun s => f (Fin.cons true s)) + signMean (fun s => f (Fin.cons false s))) := by
  have hsum : (∑ s, f s) =
      (∑ s, f (Fin.cons true s)) + ∑ s, f (Fin.cons false s) := by
    let e : Bool × Signs n ≃ Signs (n + 1) := Fin.consEquiv (fun _ => Bool)
    calc
      _ = ∑ p : Bool × Signs n, f (e p) := (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_bool]; rfl
  rw [signMean, hsum, pow_succ, mul_inv_rev]
  simp only [signMean, ← smul_add, smul_smul, one_div]

/-- Conditional sign average revealing the first `k` coordinates. The
base data stay fixed when passing to either branch. -/
noncomputable def signProjection : (n k : ℕ) → (Signs n → E) → Signs n → E
  | _, 0, f, _ => signMean f
  | 0, _ + 1, f, s => f s
  | n + 1, k + 1, f, s => signProjection n k (fun t => f (Fin.cons (s 0) t)) (Fin.tail s)

/-- The averaged plus/minus difference at a zero-based reveal index. -/
noncomputable def branchDifference : (n k : ℕ) → (Signs n → E) → Signs n → E
  | 0, _, _, _ => 0
  | _ + 1, 0, f, _ =>
    signMean (fun t => f (Fin.cons true t)) - signMean (fun t => f (Fin.cons false t))
  | n + 1, k + 1, f, s => branchDifference n k (fun t => f (Fin.cons (s 0) t)) (Fin.tail s)

def signValue (b : Bool) : ℝ := if b then 1 else -1

/-- The increment of the prefix projection is exactly one half the
revealed sign times the averaged forced-sign difference. -/
theorem signProjection_succ_sub {n k : ℕ} (hk : k < n) (f : Signs n → E) (s : Signs n) :
    signProjection n (k + 1) f s - signProjection n k f s =
      ((1 / 2 : ℝ) * signValue (s ⟨k, hk⟩)) • branchDifference n k f s := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simp only [signProjection, branchDifference, signMean_succ (n := n), signValue]
      cases hs : s 0 <;> simp [hs] <;> module
    | succ k =>
      simp only [signProjection, branchDifference]
      exact ih (by omega) _ _

theorem signProjection_end {n : ℕ} (f : Signs n → E) (s : Signs n) :
    signProjection n n f s = f s := by
  induction n with
  | zero => exact signMean_zero_dim f s
  | succ n ih =>
    simp only [signProjection, ih, Fin.cons_self_tail]

/-- Replacing one sign leaves all other sampled signs unchanged. -/
def forceSign {n : ℕ} (s : Signs n) (i : Fin n) (e : Bool) : Signs n :=
  Function.update s i e

theorem forceSign_cons_zero {n : ℕ} (b e : Bool) (s : Signs n) :
    forceSign (Fin.cons b s) 0 e = Fin.cons e s := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [forceSign]
  · simp [forceSign, Fin.succ_ne_zero]

theorem forceSign_cons_succ {n : ℕ} (b e : Bool) (s : Signs n) (i : Fin n) :
    forceSign (Fin.cons b s) i.succ e = Fin.cons b (forceSign s i e) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [forceSign, Ne.symm (Fin.succ_ne_zero i)]
  · by_cases h : j = i
    · subst j
      simp [forceSign]
    · have h' : j.succ ≠ i.succ := fun hji => h (Fin.succ_inj.mp hji)
      simp [forceSign, Function.update_of_ne, h, h']

/-- Identification with the forced-sign pair in the paper. In both
branches the same suffix coordinates are averaged with equal weights. -/
theorem projection_forceSign_difference {n : ℕ} (i : Fin n) (f : Signs n → E) (s : Signs n) :
    signProjection n i.val (fun t => f (forceSign t i true) - f (forceSign t i false)) s =
      branchDifference n i.val f s := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, signProjection, branchDifference, signMean_succ, forceSign_cons_zero,
        ← two_smul ℝ, smul_smul]
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, signMean_sub]
    · simp only [Fin.val_succ, signProjection, branchDifference, forceSign_cons_succ]
      exact ih j (fun u => f (Fin.cons (s 0) u)) (Fin.tail s)

/-- Both projected quantities depend only on the already revealed
prefix. This applies to any upstream data computed from that prefix. -/
theorem signProjection_eq_of_prefix {n k : ℕ} (f : Signs n → E) {s t : Signs n}
    (h : ∀ i : Fin n, i.val < k → s i = t i) :
    signProjection n k f s = signProjection n k f t := by
  induction n generalizing k with
  | zero => have he : s = t := funext fun i => Fin.elim0 i
            rw [he]
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [signProjection, h 0 (Nat.zero_lt_succ _)]
      exact ih _ (fun i hi => h i.succ (Nat.succ_lt_succ hi))

theorem branchDifference_eq_of_prefix {n : ℕ} (i : Fin n) (f : Signs n → E)
    {s t : Signs n} (h : ∀ j : Fin n, j.val < i.val → s j = t j) :
    branchDifference n i.val f s = branchDifference n i.val f t := by
  rw [← projection_forceSign_difference, ← projection_forceSign_difference]
  exact signProjection_eq_of_prefix _ h

/-- The tested conditional average. A linear test chosen from the
base data and the revealed prefix can be pulled through the average. -/
theorem signMean_test_projection {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    {n k : ℕ} (f : Signs n → E) (T : Signs n → E →ₗ[ℝ] E')
    (hT : ∀ s t, (∀ i : Fin n, i.val < k → s i = t i) → T s = T t) :
    signMean (fun s => T s (signProjection n k f s)) = signMean (fun s => T s (f s)) := by
  induction n generalizing k with
  | zero =>
    let s : Signs 0 := fun i => Fin.elim0 i
    rw [signMean_zero_dim _ s, signMean_zero_dim _ s]
    cases k <;> simp [signProjection, signMean_zero_dim f s]
  | succ n ih =>
    cases k with
    | zero =>
      let z : Signs (n + 1) := fun _ => false
      have h (s : Signs (n + 1)) : T s = T z := hT _ _ (fun _ hi => (Nat.not_lt_zero _ hi).elim)
      simp_rw [h, signProjection, signMean_const, signMean_linear]
    | succ k =>
      rw [signMean_succ, signMean_succ]
      simp only [signProjection, Fin.cons_zero, Fin.tail_cons]
      congr 2
      · exact ih (fun t => f (Fin.cons true t)) (fun t => T (Fin.cons true t))
          (fun s t h => hT _ _ (fun i => Fin.cases (fun _ => rfl)
            (fun j hj => h j (Nat.lt_of_succ_lt_succ hj)) i))
      · exact ih (fun t => f (Fin.cons false t)) (fun t => T (Fin.cons false t))
          (fun s t h => hT _ _ (fun i => Fin.cases (fun _ => rfl)
            (fun j hj => h j (Nat.lt_of_succ_lt_succ hj)) i))

theorem signProjection_eq_zero_of_prefix_fiber {n k : ℕ}
    (f : Signs n → E) (s : Signs n)
    (hf : ∀ t, (∀ i : Fin n, i.val < k → t i = s i) → f t = 0) :
    signProjection n k f s = 0 := by
  induction n generalizing k with
  | zero =>
    have hs := hf s (fun _ _ => rfl)
    cases k <;> simp [signProjection, signMean_zero_dim f s, hs]
  | succ n ih =>
    cases k with
    | zero =>
      have he : f = fun _ => 0 := funext fun t => hf t (fun _ hi => (Nat.not_lt_zero _ hi).elim)
      rw [he, signProjection, signMean_const]
    | succ k =>
      refine ih (fun t => f (Fin.cons (s 0) t)) (Fin.tail s) (fun t ht => hf _ ?_)
      intro i
      refine Fin.cases (fun _ => by simp) (fun j hj => ?_) i
      simpa only [Fin.cons_succ, Fin.tail_def] using ht j (Nat.lt_of_succ_lt_succ hj)

/-- A proposal gate is decided by the past. If both forced-sign
constructions coincide whenever the gate is closed, its averaged
increment vanishes there as well. -/
theorem branchDifference_eq_zero_off_selection {n : ℕ} (i : Fin n) (f : Signs n → E)
    {selected : Signs n → Prop}
    (hpast : ∀ s t, (∀ j : Fin n, j.val < i.val → s j = t j) → (selected s ↔ selected t))
    (hskip : ∀ s, ¬ selected s → f (forceSign s i true) = f (forceSign s i false))
    {s : Signs n} (hs : ¬ selected s) :
    branchDifference n i.val f s = 0 := by
  rw [← projection_forceSign_difference]
  exact signProjection_eq_zero_of_prefix_fiber _ s
    (fun t ht => sub_eq_zero.mpr (hskip t fun h => hs ((hpast t s ht).mp h)))

/-- Fill the unobserved coordinates of a prefix with an independent
sign array. -/
def fillSuffix {n : ℕ} (k : ℕ) (s u : Signs n) : Signs n :=
  fun i => if i.val < k then s i else u i

@[simp] theorem fillSuffix_zero {n : ℕ} (s u : Signs n) : fillSuffix 0 s u = u := by
  funext i
  simp [fillSuffix]

theorem signProjection_eq_mean_fill {n k : ℕ} (f : Signs n → E) (s : Signs n) :
    signProjection n k f s = signMean (fun u => f (fillSuffix k s u)) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp only [signProjection, fillSuffix_zero]
    | succ k => rw [signProjection, signMean_zero_dim _ s]
                exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    cases k with
    | zero => simp only [signProjection, fillSuffix_zero]
    | succ k =>
      have hfill (b : Bool) (u : Signs n) :
          fillSuffix (k + 1) s (Fin.cons b u) =
            Fin.cons (s 0) (fillSuffix k (Fin.tail s) u) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [fillSuffix]
        · simp [fillSuffix, Fin.tail_def]
      rw [signProjection, ih, signMean_succ]
      simp only [hfill, ← two_smul ℝ, smul_smul]
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

end Linear

/-- Chronological replay, with base noise and uniforms fixed in the
transition. A selected move may depend on the current sign. -/
def replayPrefix {S : Type*} (step : ℕ → S → Bool → S) (start : S) (signs : ℕ → Bool) : ℕ → S
  | 0 => start
  | k + 1 => step k (replayPrefix step start signs k) (signs k)

theorem replayPrefix_eq_of_agree {S : Type*} (step : ℕ → S → Bool → S) (start : S)
    {s t : ℕ → Bool} {k : ℕ} (h : ∀ j < k, s j = t j) :
    replayPrefix step start s k = replayPrefix step start t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [replayPrefix, replayPrefix, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-- Forcing the present sign or any future sign preserves every
previous proposal and hence the decision at the present proposal. -/
theorem replayPrefix_force_future {S : Type*} (step : ℕ → S → Bool → S) (start : S)
    (s : ℕ → Bool) {k i : ℕ} (hki : k ≤ i) (b : Bool) :
    replayPrefix step start (Function.update s i b) k = replayPrefix step start s k :=
  replayPrefix_eq_of_agree step start (fun _ hj => Function.update_of_ne (Nat.ne_of_lt (hj.trans_le hki)) b s)

/-- When the transition skips a proposal, forcing its sign leaves the
entire replay unchanged, including every later proposal. -/
theorem replayPrefix_force_skipped {S : Type*} (step : ℕ → S → Bool → S) (start : S)
    (s : ℕ → Bool) (i : ℕ) (b : Bool)
    (hskip : step i (replayPrefix step start s i) true = step i (replayPrefix step start s i) false)
    (k : ℕ) :
    replayPrefix step start (Function.update s i b) k = replayPrefix step start s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [replayPrefix, replayPrefix, ih]
    by_cases hk : k = i
    · subst k
      rw [Function.update_self]
      cases b <;> cases hs : s i <;> simp_all
    · rw [Function.update_of_ne hk]

/-- Extend a finite sampled history for chronological replay. Indices
beyond the finite grid are never read by the replay. -/
def extendSigns {n : ℕ} (s : Signs n) (j : ℕ) : Bool :=
  if hj : j < n then s ⟨j, hj⟩ else false

theorem extendSigns_forceSign {n : ℕ} (s : Signs n) (i : Fin n) (b : Bool) :
    extendSigns (forceSign s i b) = Function.update (extendSigns s) i.val b := by
  funext j
  by_cases he : j = i.val
  · subst j
    simp [extendSigns, forceSign, i.isLt]
  · by_cases hj : j < n
    · have hn : (⟨j, hj⟩ : Fin n) ≠ i := fun h => he (congrArg Fin.val h)
      simp [extendSigns, hj, forceSign, Function.update_of_ne, he, hn]
    · simp [extendSigns, hj, Function.update_of_ne, he]

/-- In chronological replay the gate uses the state before the current
sign. A closed gate makes the full continuation and its projected
difference identical for the two forced signs. -/
theorem replay_branchDifference_eq_zero_of_unselected {S E : Type*}
    [AddCommGroup E] [Module ℝ E] {n : ℕ} (i : Fin n)
    (step : ℕ → S → Bool → S) (start : S) (output : S → E) (selected : S → Prop)
    (hskip : ∀ a, ¬ selected a → step i.val a true = step i.val a false)
    {s : Signs n}
    (hs : ¬ selected (replayPrefix step start (extendSigns s) i.val)) :
    branchDifference n i.val (fun t => output (replayPrefix step start (extendSigns t) n)) s = 0 := by
  apply branchDifference_eq_zero_off_selection (selected :=
    fun t => selected (replayPrefix step start (extendSigns t) i.val)) i _
  · intro s₁ s₂ hagree
    have hstate : replayPrefix step start (extendSigns s₁) i.val =
        replayPrefix step start (extendSigns s₂) i.val := by
      apply replayPrefix_eq_of_agree
      intro j hj
      have hjn := hj.trans i.isLt
      simpa only [extendSigns, dif_pos hjn] using hagree ⟨j, hjn⟩ hj
    rw [hstate]
  · intro t ht
    simp only [extendSigns_forceSign]
    rw [replayPrefix_force_skipped step start (extendSigns t) i.val true (hskip _ ht),
      replayPrefix_force_skipped step start (extendSigns t) i.val false (hskip _ ht)]
  · exact hs

end SBM.SelectionSignProjection
