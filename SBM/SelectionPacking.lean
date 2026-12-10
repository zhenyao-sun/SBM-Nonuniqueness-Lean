import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace SBM.SelectionPacking

/-- Process the proposals with indices below `n` in increasing order. The cost
is evaluated against the accepted prefix. -/
noncomputable def accepted (proposals : Finset ℕ) (cost : ℕ → ℕ → ℝ) (K : ℝ) :
    ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => by
      classical
      let s := accepted proposals cost K n
      exact if n ∈ proposals ∧ (∑ j ∈ s, cost n j) ≤ K then insert n s else s

variable {proposals : Finset ℕ} {cost : ℕ → ℕ → ℝ} {K : ℝ} {i j n : ℕ}

private theorem mem_accepted_succ {i n : ℕ} :
    i ∈ accepted proposals cost K (n + 1) ↔
      i ∈ accepted proposals cost K n ∨
        (i = n ∧ n ∈ proposals ∧ (∑ j ∈ accepted proposals cost K n, cost n j) ≤ K) := by
  classical
  by_cases h : n ∈ proposals ∧ (∑ j ∈ accepted proposals cost K n, cost n j) ≤ K
  · simp [accepted, h, or_comm]
  · simp [accepted, h]

theorem mem_proposals_of_mem_accepted
    (hi : i ∈ accepted proposals cost K n) : i ∈ proposals := by
  induction n with
  | zero => simp [accepted] at hi
  | succ n ih =>
    rcases mem_accepted_succ.mp hi with hi | ⟨rfl, h, _⟩
    · exact ih hi
    · exact h

theorem lt_of_mem_accepted (hi : i ∈ accepted proposals cost K n) : i < n := by
  induction n with
  | zero => simp [accepted] at hi
  | succ n ih =>
    rcases mem_accepted_succ.mp hi with hi | ⟨rfl, _, _⟩
    · exact (ih hi).step
    · exact Nat.lt_succ_self _

theorem mem_accepted_prefix (hin : i ≤ n) :
    j ∈ accepted proposals cost K i ↔ j ∈ accepted proposals cost K n ∧ j < i := by
  induction n, hin using Nat.le_induction with
  | base => exact ⟨fun h => ⟨h, lt_of_mem_accepted h⟩, And.left⟩
  | succ n hin ih =>
    rw [ih, mem_accepted_succ]
    constructor
    · rintro ⟨hj, hji⟩
      exact ⟨Or.inl hj, hji⟩
    · rintro ⟨hj | ⟨rfl, _, _⟩, hji⟩
      · exact ⟨hj, hji⟩
      · exact (Nat.not_lt_of_ge hin hji).elim

/-- The final accepted set identifies the decision at each proposal index. -/
theorem mem_accepted_iff (hin : i < n) :
    i ∈ accepted proposals cost K n ↔
      i ∈ proposals ∧
        (∑ j ∈ (accepted proposals cost K n).filter (· < i), cost i j) ≤ K := by
  classical
  have hprefix : (accepted proposals cost K n).filter (· < i) =
      accepted proposals cost K i := by
    ext j
    exact (Finset.mem_filter.trans (mem_accepted_prefix hin.le).symm)
  rw [hprefix]
  have hdecision := mem_accepted_prefix (j := i) (proposals := proposals) (cost := cost)
    (K := K) (Nat.succ_le_of_lt hin)
  rw [mem_accepted_succ] at hdecision
  have hi : i ∉ accepted proposals cost K i :=
    fun h => (Nat.lt_irrefl i) (lt_of_mem_accepted h)
  simpa [hi] using hdecision.symm

/-- The packing estimate uses the cost at the last accepted neighbor. The
center itself contributes one term to that cost, accounting for the last
neighbor's mass. -/
theorem later_card_mul_le (s : Finset ℕ) (d : ℕ → ℕ → ℝ) {m β K r : ℝ} {i : ℕ}
    (hm : 0 ≤ m) (hβ : 0 ≤ β) (hK : 0 ≤ K) (hr : 0 < r) (hi : i ∈ s)
    (hsymm : ∀ a b, d a b = d b a)
    (htriangle : ∀ a b c, d a c ≤ d a b + d b c)
    (hd : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 0 < d a b)
    (hcost : ∀ a ∈ s,
      (∑ b ∈ s.filter (· < a), m * d a b ^ (-β)) ≤ K) :
    ((s.filter fun j => i < j ∧ d j i ≤ r).card : ℝ) * m ≤
      K * (2 * r) ^ β := by
  classical
  let near := s.filter fun j => i < j ∧ d j i ≤ r
  change (near.card : ℝ) * m ≤ K * (2 * r) ^ β
  by_cases hnear : near.Nonempty
  · let last := near.max' hnear
    have hlast : last ∈ near := Finset.max'_mem near hnear
    have hlast' := Finset.mem_filter.mp hlast
    have hinot : i ∉ near := fun h => (Nat.lt_irrefl i) (Finset.mem_filter.mp h).2.1
    let payers := insert i (near.erase last)
    have hcard : payers.card = near.card := by
      rw [Finset.card_insert_of_notMem (fun h => hinot (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem hlast]
      have := Finset.card_pos.mpr hnear
      omega
    have hpayers : payers ⊆ s.filter (· < last) := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Finset.mem_filter.mpr ⟨hi, hlast'.2.1⟩
      have hb' := Finset.mem_erase.mp hb
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb'.2).1,
        lt_of_le_of_ne (Finset.le_max' near b hb'.2) hb'.1⟩
    have hr2 : 0 < 2 * r := by positivity
    have hterm (b : ℕ) (hb : b ∈ payers) :
        m ≤ (m * d last b ^ (-β)) * (2 * r) ^ β := by
      have hb' := Finset.mem_filter.mp (hpayers hb)
      have hpos := hd last hlast'.1 b hb'.1 (Nat.ne_of_gt hb'.2)
      have hdist : d last b ≤ 2 * r := by
        rcases Finset.mem_insert.mp hb with rfl | hb
        · linarith [hlast'.2.2]
        · have hbnear := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2.2
          calc
            d last b ≤
                d last i + d i b := htriangle _ _ _
            _ ≤ 2 * r := by rw [hsymm i b]; linarith [hlast'.2.2]
      have hp : 0 < d last b ^ β := Real.rpow_pos_of_pos hpos _
      have hpow := Real.rpow_le_rpow hpos.le hdist hβ
      rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, div_mul_eq_mul_div]
      exact (le_div_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hpow hm)
    calc
      (near.card : ℝ) * m = ∑ _b ∈ payers, m := by simp [hcard, nsmul_eq_mul]
      _ ≤ ∑ b ∈ payers, (m * d last b ^ (-β)) * (2 * r) ^ β :=
        Finset.sum_le_sum hterm
      _ = (∑ b ∈ payers, m * d last b ^ (-β)) * (2 * r) ^ β :=
        (Finset.sum_mul ..).symm
      _ ≤ K * (2 * r) ^ β := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (hcost last hlast'.1)) (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg hpayers fun b hb _ => ?_
        obtain ⟨hbs, hbl⟩ := Finset.mem_filter.mp hb
        exact mul_nonneg hm (Real.rpow_nonneg (hd last hlast'.1 b hbs (Nat.ne_of_gt hbl)).le _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnear]
    simpa using mul_nonneg hK (Real.rpow_nonneg (by positivity : 0 ≤ 2 * r) β)

/-- Bound the total charged mass and the local mass from one selection history.
The contribution function may already incorporate a spatial or temporal
restriction of each source. -/
theorem source_budget (s : Finset ℕ) (d : ℕ → ℕ → ℝ) (mass : ℕ → ℝ)
    {m β K r : ℝ} {i : ℕ} (hm : 0 ≤ m) (hβ : 0 ≤ β) (hK : 0 ≤ K)
    (hr : 0 < r) (hi : i ∈ s)
    (hsymm : ∀ a b, d a b = d b a)
    (htriangle : ∀ a b c, d a c ≤ d a b + d b c)
    (hd : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 0 < d a b)
    (hcost : ∀ a ∈ s,
      (∑ b ∈ s.filter (· < a), m * d a b ^ (-β)) ≤ K)
    (hmass : ∀ j ∈ s, mass j ≤ m) :
    (∑ j ∈ s, mass j) ≤ (s.card : ℝ) * m ∧
      (∑ j ∈ s.filter (fun j => i < j ∧ d j i ≤ r), mass j) ≤
        K * (2 * r) ^ β := by
  classical
  constructor
  · calc
      (∑ j ∈ s, mass j) ≤ ∑ _j ∈ s, m := Finset.sum_le_sum hmass
      _ = _ := by simp [nsmul_eq_mul]
  · calc
      _ ≤ ∑ _j ∈ s.filter (fun j => i < j ∧ d j i ≤ r), m :=
        Finset.sum_le_sum fun j hj => hmass j (Finset.mem_filter.mp hj).1
      _ ≤ _ := by
        simpa [nsmul_eq_mul] using later_card_mul_le s d hm hβ hK hr hi hsymm htriangle hd hcost

/-- At one rejected proposal, bound its mass by the sum of charges from its
earlier proposal partners. -/
theorem rejection_charge_at (han : i < n) (hi : i ∈ proposals)
    (hreject : i ∉ accepted proposals cost K n) (hK : 0 < K)
    {m : ℝ} (hm : 0 ≤ m) (hnonneg : ∀ a b : ℕ, 0 ≤ cost a b) :
    m ≤ (∑ b ∈ proposals.filter (· < i), m * cost i b) / K := by
  classical
  have hfail : K < ∑ b ∈ (accepted proposals cost K n).filter (· < i), cost i b :=
    lt_of_not_ge fun h => hreject ((mem_accepted_iff han).mpr ⟨hi, h⟩)
  have hsub : (accepted proposals cost K n).filter (· < i) ⊆
      proposals.filter (· < i) := by
    intro b hb
    exact Finset.mem_filter.mpr
      ⟨mem_proposals_of_mem_accepted (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2⟩
  rw [← Finset.mul_sum, le_div_iff₀ hK]
  exact mul_le_mul_of_nonneg_left
    (hfail.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hnonneg i b))) hm

/-- Charge rejection to ordered proposal pairs, each appearing once in the
sum over earlier partners. -/
theorem rejection_charge (hbound : ∀ a ∈ proposals, a < n) (hK : 0 < K)
    {m : ℝ} (hm : 0 ≤ m) (hnonneg : ∀ a b : ℕ, 0 ≤ cost a b) :
    ((proposals \ accepted proposals cost K n).card : ℝ) * m ≤
      (∑ a ∈ proposals, ∑ b ∈ proposals.filter (· < a), m * cost a b) / K := by
  classical
  let rejected := proposals \ accepted proposals cost K n
  have hcharge (a : ℕ) (ha : a ∈ rejected) :
      m ≤ (∑ b ∈ proposals.filter (· < a), m * cost a b) / K := by
    have ha' := Finset.mem_sdiff.mp ha
    exact rejection_charge_at (hbound a ha'.1) ha'.1 ha'.2 hK hm hnonneg
  change (rejected.card : ℝ) * m ≤ _
  calc
    (rejected.card : ℝ) * m = ∑ _a ∈ rejected, m := by simp [nsmul_eq_mul]
    _ ≤ ∑ a ∈ rejected, (∑ b ∈ proposals.filter (· < a), m * cost a b) / K :=
      Finset.sum_le_sum hcharge
    _ ≤ ∑ a ∈ proposals, (∑ b ∈ proposals.filter (· < a), m * cost a b) / K :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun a _ _ =>
        div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg hm (hnonneg a b)) hK.le
    _ = _ := (Finset.sum_div ..).symm

/-- Proposal pairs indexed by (later proposal, earlier proposal). -/
def orderedPairs (proposals : Finset ℕ) : Finset (ℕ × ℕ) :=
  (proposals.product proposals).filter fun p => p.2 < p.1

theorem sum_orderedPairs (proposals : Finset ℕ) {R : Type*} [AddCommMonoid R]
    (f : ℕ × ℕ → R) :
    (∑ p ∈ orderedPairs proposals, f p) =
      ∑ a ∈ proposals, ∑ b ∈ proposals.filter (· < a), f (a, b) := by
  classical
  apply Finset.sum_finset_product
  intro p
  simp [orderedPairs, and_assoc]

/-- For the selection rule with inverse-power interaction costs, the
rejection charge is the ordered-pair energy with weights `m ^ 2`. -/
theorem rejection_charge_energy (d : ℕ → ℕ → ℝ) {β m : ℝ}
    (hbound : ∀ a ∈ proposals, a < n) (hK : 0 < K) (hm : 0 ≤ m)
    (hd : ∀ a b, 0 ≤ d a b) :
    ((proposals \ accepted proposals (fun a b => m * d a b ^ (-β)) K n).card : ℝ) * m ≤
      (∑ p ∈ orderedPairs proposals, m ^ 2 * d p.1 p.2 ^ (-β)) / K := by
  rw [sum_orderedPairs]
  simpa only [pow_two, mul_assoc] using
    rejection_charge (cost := fun a b => m * d a b ^ (-β)) hbound hK hm
      (fun a b => mul_nonneg hm (Real.rpow_nonneg (hd a b) _))

end SBM.SelectionPacking
