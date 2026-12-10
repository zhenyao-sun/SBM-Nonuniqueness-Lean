import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Pseudo.Basic

open Filter Set Topology

noncomputable section

namespace SBM

/-- The closed unit time-space rectangle with the maximum metric. -/
def unitTimeSpaceRectangle : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The dyadic mesh length. -/
def rectangleMesh (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem rectangleMesh_pos (n : ℕ) : 0 < rectangleMesh n := by
  unfold rectangleMesh
  positivity

theorem rectangleMesh_succ (n : ℕ) : rectangleMesh (n + 1) = rectangleMesh n / 2 := by
  simp [rectangleMesh, pow_succ, div_eq_mul_inv]

private theorem rectangleMesh_mul_scale (n : ℕ) :
    rectangleMesh n * (2 : ℝ) ^ n = 1 := by
  rw [rectangleMesh, ← mul_pow]
  norm_num

/-- Label each grid vertex with each of the two axis directions. At the
boundary, the outward edge is taken to have length zero. -/
abbrev RectangleEdge (n : ℕ) := Fin (2 ^ n + 1) × Fin (2 ^ n + 1) × Bool

private def rectangleNode (n i j : ℕ) : ℝ × ℝ :=
  ((i : ℝ) * rectangleMesh n, (j : ℝ) * rectangleMesh n)

def rectangleEdgeStart (n : ℕ) (e : RectangleEdge n) : ℝ × ℝ :=
  rectangleNode n e.1 e.2.1

def rectangleEdgeFinish (n : ℕ) (e : RectangleEdge n) : ℝ × ℝ :=
  if e.2.2 then rectangleNode n (min (e.1 + 1) (2 ^ n)) e.2.1
  else rectangleNode n e.1 (min (e.2.1 + 1) (2 ^ n))

private theorem rectangleNode_mem {n i j : ℕ} (hi : i ≤ 2 ^ n) (hj : j ≤ 2 ^ n) :
    rectangleNode n i j ∈ unitTimeSpaceRectangle := by
  have h (k : ℕ) (hk : k ≤ 2 ^ n) : (k : ℝ) * rectangleMesh n ∈ Icc 0 1 := by
    refine ⟨mul_nonneg (by positivity) (rectangleMesh_pos n).le, ?_⟩
    have hscale : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
    calc
      _ ≤ (2 : ℝ) ^ n * rectangleMesh n :=
        mul_le_mul_of_nonneg_right hscale (rectangleMesh_pos n).le
      _ = 1 := by rw [mul_comm, rectangleMesh_mul_scale]
  exact ⟨h i hi, h j hj⟩

theorem rectangleEdgeStart_mem (n : ℕ) (e : RectangleEdge n) :
    rectangleEdgeStart n e ∈ unitTimeSpaceRectangle :=
  rectangleNode_mem (Nat.le_of_lt_succ e.1.isLt) (Nat.le_of_lt_succ e.2.1.isLt)

theorem rectangleEdgeFinish_mem (n : ℕ) (e : RectangleEdge n) :
    rectangleEdgeFinish n e ∈ unitTimeSpaceRectangle := by
  unfold rectangleEdgeFinish
  split
  · exact rectangleNode_mem (min_le_right _ _) (Nat.le_of_lt_succ e.2.1.isLt)
  · exact rectangleNode_mem (Nat.le_of_lt_succ e.1.isLt) (min_le_right _ _)

private theorem abs_cast_min_succ_sub_le (m i : ℕ) (hi : i ≤ m) :
    |(min (i + 1) m : ℕ) - (i : ℝ)| ≤ 1 := by
  have h₁ : i ≤ min (i + 1) m := le_min (Nat.le_succ _) hi
  have h₂ : (min (i + 1) m : ℕ) ≤ i + 1 := min_le_left _ _
  have h₁' : (i : ℝ) ≤ (min (i + 1) m : ℕ) := by exact_mod_cast h₁
  have h₂' : ((min (i + 1) m : ℕ) : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast h₂
  rw [abs_of_nonneg (sub_nonneg.mpr h₁')]
  linarith

theorem dist_rectangleEdge (n : ℕ) (e : RectangleEdge n) :
    dist (rectangleEdgeFinish n e) (rectangleEdgeStart n e) ≤ rectangleMesh n := by
  have hn := (rectangleMesh_pos n).le
  unfold rectangleEdgeFinish rectangleEdgeStart
  split
  · change dist (rectangleNode n (min (e.1.val + 1) (2 ^ n)) e.2.1.val)
      (rectangleNode n e.1.val e.2.1.val) ≤ _
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨?_, by simpa [rectangleNode] using hn⟩
    simp only [rectangleNode, Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hn]
    simpa using mul_le_mul_of_nonneg_right
      (abs_cast_min_succ_sub_le _ _ (Nat.le_of_lt_succ e.1.isLt)) hn
  · change dist (rectangleNode n e.1.val (min (e.2.1.val + 1) (2 ^ n)))
      (rectangleNode n e.1.val e.2.1.val) ≤ _
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨by simpa [rectangleNode] using hn, ?_⟩
    simp only [rectangleNode, Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg hn]
    simpa using mul_le_mul_of_nonneg_right
      (abs_cast_min_succ_sub_le _ _ (Nat.le_of_lt_succ e.2.1.isLt)) hn

private def rectangleIndex (n : ℕ) (x : ℝ) : ℕ := ⌊x * (2 : ℝ) ^ n⌋₊

private theorem rectangleIndex_le (n : ℕ) {x : ℝ} (hx : x ≤ 1) :
    rectangleIndex n x ≤ 2 ^ n := by
  apply Nat.floor_le_of_le
  simpa using mul_le_mul_of_nonneg_right hx (show 0 ≤ (2 : ℝ) ^ n by positivity)

private theorem rectangleIndex_succ (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    2 * rectangleIndex n x ≤ rectangleIndex (n + 1) x ∧
      rectangleIndex (n + 1) x ≤ 2 * rectangleIndex n x + 1 := by
  have hx₀ : 0 ≤ x * (2 : ℝ) ^ n := by positivity
  have hlo := Nat.floor_le hx₀
  have hhi := Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)
  change (rectangleIndex n x : ℝ) ≤ _ at hlo
  change _ < (rectangleIndex n x : ℝ) + 1 at hhi
  constructor
  · apply Nat.le_floor
    push_cast
    rw [pow_succ]
    linarith
  · suffices h : rectangleIndex (n + 1) x < 2 * rectangleIndex n x + 2 by omega
    apply (Nat.floor_lt (show 0 ≤ x * (2 : ℝ) ^ (n + 1) by positivity)).mpr
    push_cast
    rw [pow_succ]
    linarith

private theorem rectangleIndex_near (n : ℕ) {x y : ℝ} (hy : 0 ≤ y)
    (hxy : x - y ≤ rectangleMesh n) : rectangleIndex n x ≤ rectangleIndex n y + 1 := by
  have hpos : 0 ≤ y * (2 : ℝ) ^ n := by positivity
  have hm := mul_le_mul_of_nonneg_right hxy (show 0 ≤ (2 : ℝ) ^ n by positivity)
  rw [rectangleMesh_mul_scale, sub_mul] at hm
  have hle : x * (2 : ℝ) ^ n ≤ y * (2 : ℝ) ^ n + 1 := by linarith
  exact (Nat.floor_mono hle).trans_eq (by simpa using Nat.floor_add_natCast hpos 1)

def rectangleApproximation (n : ℕ) (x : ℝ × ℝ) : ℝ × ℝ :=
  rectangleNode n (rectangleIndex n x.1) (rectangleIndex n x.2)

theorem rectangleApproximation_mem (n : ℕ) {x : ℝ × ℝ} (hx : x ∈ unitTimeSpaceRectangle) :
    rectangleApproximation n x ∈ unitTimeSpaceRectangle :=
  rectangleNode_mem (rectangleIndex_le n hx.1.2) (rectangleIndex_le n hx.2.2)

theorem dist_rectangleApproximation (n : ℕ) {x : ℝ × ℝ}
    (hx : x ∈ unitTimeSpaceRectangle) :
    dist (rectangleApproximation n x) x ≤ rectangleMesh n := by
  have hb (z : ℝ) (hz : 0 ≤ z) : |(rectangleIndex n z : ℝ) * rectangleMesh n - z| ≤ rectangleMesh n := by
    have hlo := mul_le_mul_of_nonneg_right
      (Nat.floor_le (show 0 ≤ z * (2 : ℝ) ^ n by positivity)) (rectangleMesh_pos n).le
    have hhi := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (z * (2 : ℝ) ^ n)) (rectangleMesh_pos n)
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ n), rectangleMesh_mul_scale, mul_one] at hlo hhi
    change (rectangleIndex n z : ℝ) * rectangleMesh n ≤ z at hlo
    change z < ((rectangleIndex n z : ℝ) + 1) * rectangleMesh n at hhi
    rw [add_mul, one_mul] at hhi
    exact abs_le.mpr ⟨by linarith, by linarith [rectangleMesh_pos n]⟩
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨by simpa [rectangleApproximation, rectangleNode, Real.dist_eq] using hb x.1 hx.1.1,
    by simpa [rectangleApproximation, rectangleNode, Real.dist_eq] using hb x.2 hx.2.1⟩

private theorem near_rectangleNodes {f : ℝ × ℝ → ℝ} {n i j k l : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ e : RectangleEdge n,
      |f (rectangleEdgeFinish n e) - f (rectangleEdgeStart n e)| ≤ M)
    (hi : i ≤ 2 ^ n) (hj : j ≤ 2 ^ n) (hk : k ≤ 2 ^ n) (hl : l ≤ 2 ^ n)
    (hik : i ≤ k + 1 ∧ k ≤ i + 1) (hjl : j ≤ l + 1 ∧ l ≤ j + 1) :
    |f (rectangleNode n i j) - f (rectangleNode n k l)| ≤ 2 * M := by
  have hh (a b y : ℕ) (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hy : y ≤ 2 ^ n)
      (h₁ : a ≤ b + 1) (h₂ : b ≤ a + 1) :
      |f (rectangleNode n a y) - f (rectangleNode n b y)| ≤ M := by
    by_cases heq : a = b
    · subst b
      simpa
    · rcases lt_or_gt_of_ne heq with hab | hba
      · have hab' : b = a + 1 := by omega
        let e : RectangleEdge n := (⟨a, Nat.lt_succ_of_le ha⟩, ⟨y, Nat.lt_succ_of_le hy⟩, true)
        have he := h e
        simpa [e, rectangleEdgeFinish, rectangleEdgeStart, ← hab', min_eq_left hb, abs_sub_comm] using he
      · have hab' : a = b + 1 := by omega
        let e : RectangleEdge n := (⟨b, Nat.lt_succ_of_le hb⟩, ⟨y, Nat.lt_succ_of_le hy⟩, true)
        have he := h e
        simpa [e, rectangleEdgeFinish, rectangleEdgeStart, ← hab', min_eq_left ha] using he
  have hv (a b x : ℕ) (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hx : x ≤ 2 ^ n)
      (h₁ : a ≤ b + 1) (h₂ : b ≤ a + 1) :
      |f (rectangleNode n x a) - f (rectangleNode n x b)| ≤ M := by
    by_cases heq : a = b
    · subst b
      simpa
    · rcases lt_or_gt_of_ne heq with hab | hba
      · have hab' : b = a + 1 := by omega
        let e : RectangleEdge n := (⟨x, Nat.lt_succ_of_le hx⟩, ⟨a, Nat.lt_succ_of_le ha⟩, false)
        have he := h e
        simpa [e, rectangleEdgeFinish, rectangleEdgeStart, ← hab', min_eq_left hb, abs_sub_comm] using he
      · have hab' : a = b + 1 := by omega
        let e : RectangleEdge n := (⟨x, Nat.lt_succ_of_le hx⟩, ⟨b, Nat.lt_succ_of_le hb⟩, false)
        have he := h e
        simpa [e, rectangleEdgeFinish, rectangleEdgeStart, ← hab', min_eq_left ha] using he
  exact (abs_sub_le _ (f (rectangleNode n k j)) _).trans
    (by linarith [hh i k j hi hk hj hik.1 hik.2, hv j l k hj hl hk hjl.1 hjl.2])

private theorem rectangleNode_double (n i j : ℕ) :
    rectangleNode (n + 1) (2 * i) (2 * j) = rectangleNode n i j := by
  apply Prod.ext
  · dsimp [rectangleNode]
    rw [Nat.cast_mul, Nat.cast_ofNat, rectangleMesh_succ]
    ring
  · dsimp [rectangleNode]
    rw [Nat.cast_mul, Nat.cast_ofNat, rectangleMesh_succ]
    ring

private theorem rectangleApproximation_step {f : ℝ × ℝ → ℝ} {n : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ e : RectangleEdge (n + 1),
      |f (rectangleEdgeFinish (n + 1) e) - f (rectangleEdgeStart (n + 1) e)| ≤ M)
    {x : ℝ × ℝ} (hx : x ∈ unitTimeSpaceRectangle) :
    |f (rectangleApproximation (n + 1) x) - f (rectangleApproximation n x)| ≤ 2 * M := by
  have h₁ := rectangleIndex_succ n hx.1.1
  have h₂ := rectangleIndex_succ n hx.2.1
  have hb₁ := rectangleIndex_le (n + 1) hx.1.2
  have hb₂ := rectangleIndex_le (n + 1) hx.2.2
  have hb₃ := h₁.1.trans hb₁
  have hb₄ := h₂.1.trans hb₂
  have hnear := near_rectangleNodes hM h hb₁ hb₂ hb₃ hb₄
    ⟨h₁.2, by omega⟩ ⟨h₂.2, by omega⟩
  rw [rectangleNode_double] at hnear
  exact hnear

private theorem rectangleApproximation_near {f : ℝ × ℝ → ℝ} {n : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ e : RectangleEdge n,
      |f (rectangleEdgeFinish n e) - f (rectangleEdgeStart n e)| ≤ M)
    {x y : ℝ × ℝ} (hx : x ∈ unitTimeSpaceRectangle) (hy : y ∈ unitTimeSpaceRectangle)
    (hxy : dist x y ≤ rectangleMesh n) :
    |f (rectangleApproximation n x) - f (rectangleApproximation n y)| ≤ 2 * M := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hxy
  exact near_rectangleNodes hM h (rectangleIndex_le n hx.1.2) (rectangleIndex_le n hx.2.2)
    (rectangleIndex_le n hy.1.2) (rectangleIndex_le n hy.2.2)
    ⟨rectangleIndex_near n hy.1.1 (le_abs_self _ |>.trans hxy.1),
      rectangleIndex_near n hx.1.1 (by linarith [(abs_le.mp hxy.1).1])⟩
    ⟨rectangleIndex_near n hy.2.1 (le_abs_self _ |>.trans hxy.2),
      rectangleIndex_near n hx.2.1 (by linarith [(abs_le.mp hxy.2).1])⟩

/-- Explicit multiplier for the unit-square Hölder seminorm. -/
noncomputable def rectangleChainingConstant (γ : ℝ) : ℝ :=
  (4 / (1 - (1 / 2 : ℝ) ^ γ) + 2) * (2 : ℝ) ^ γ

private theorem rectangleMesh_rpow (n : ℕ) (γ : ℝ) :
    rectangleMesh n ^ γ = ((1 / 2 : ℝ) ^ γ) ^ n := by
  rw [rectangleMesh, ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    mul_comm, Real.rpow_mul_natCast (by norm_num : 0 ≤ (1 / 2 : ℝ))]

theorem rectangleChainingConstant_nonneg {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ rectangleChainingConstant γ := by
  have ha : (1 / 2 : ℝ) ^ γ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  exact mul_nonneg (add_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr ha.le)) (by norm_num))
    (Real.rpow_nonneg (by norm_num) _)

/-- The dyadic values converge whenever they satisfy the geometric
edge bounds. No prior continuity assumption is required. -/
theorem tendsto_rectangleDyadicValues {f : ℝ × ℝ → ℝ}
    {γ A : ℝ} (hγ : 0 < γ) (hA : 0 ≤ A)
    (hedge : ∀ n (e : RectangleEdge n),
      |f (rectangleEdgeFinish n e) - f (rectangleEdgeStart n e)| ≤ A * rectangleMesh n ^ γ)
    {x : ℝ × ℝ} (hx : x ∈ unitTimeSpaceRectangle) :
    Tendsto (fun n => f (rectangleApproximation n x)) atTop
      (𝓝 (liminf (fun n => f (rectangleApproximation n x)) atTop)) := by
  let a : ℝ := (1 / 2 : ℝ) ^ γ
  have ha₀ : 0 ≤ a := by positivity
  have ha₁ : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  have hc : CauchySeq (fun n => f (rectangleApproximation n x)) := by
    apply cauchySeq_of_le_geometric a (2 * A) ha₁
    intro n
    rw [Real.dist_eq, abs_sub_comm]
    have he := rectangleApproximation_step (mul_nonneg hA (Real.rpow_nonneg (rectangleMesh_pos (n + 1)).le γ))
      (hedge (n + 1)) hx
    have he' : |f (rectangleApproximation (n + 1) x) - f (rectangleApproximation n x)| ≤
        2 * (A * a ^ (n + 1)) := by simpa only [rectangleMesh_rpow] using he
    refine he'.trans ?_
    rw [pow_succ]
    simpa only [mul_assoc] using mul_le_of_le_one_right (show 0 ≤ 2 * (A * a ^ n) by positivity) ha₁.le
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  simpa only [hl.liminf_eq] using hl

/-- The dyadic edge bounds give a Hölder estimate at the limits of
the dyadic approximations. -/
theorem abs_sub_le_rectangleChaining_of_tendsto {f g : ℝ × ℝ → ℝ}
    (hf : ∀ z ∈ unitTimeSpaceRectangle, Tendsto (fun n => f (rectangleApproximation n z)) atTop (𝓝 (g z)))
    {γ A : ℝ} (hγ : 0 < γ) (hA : 0 ≤ A)
    (hedge : ∀ n (e : RectangleEdge n),
      |f (rectangleEdgeFinish n e) - f (rectangleEdgeStart n e)| ≤ A * rectangleMesh n ^ γ)
    {x y : ℝ × ℝ} (hx : x ∈ unitTimeSpaceRectangle) (hy : y ∈ unitTimeSpaceRectangle) :
    |g x - g y| ≤ rectangleChainingConstant γ * A * dist x y ^ γ := by
  let a : ℝ := (1 / 2 : ℝ) ^ γ
  have ha₀ : 0 < a := by positivity
  have ha₁ : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  let C := 2 * A / (1 - a)
  have hC₀ : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) hA) (sub_nonneg.mpr ha₁.le)
  have hCeq : C * (1 - a) = 2 * A := div_mul_cancel₀ _ (by linarith)
  have hpow (n : ℕ) : A * rectangleMesh n ^ γ = A * a ^ n := by rw [rectangleMesh_rpow]
  have hstep (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ unitTimeSpaceRectangle) :
      |f (rectangleApproximation (n + 1) z) - f (rectangleApproximation n z)| ≤
        C * (a ^ n - a ^ (n + 1)) := by
    have he := rectangleApproximation_step (mul_nonneg hA (Real.rpow_nonneg (rectangleMesh_pos (n + 1)).le γ))
      (hedge (n + 1)) hz
    rw [hpow] at he
    have hp : a ^ (n + 1) ≤ a ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) ha₁.le
    refine he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hA) (by norm_num)).trans_eq ?_)
    calc
      _ = (C * (1 - a)) * a ^ n := by rw [hCeq]; ring
      _ = _ := by rw [pow_succ]; ring
  have htail (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ unitTimeSpaceRectangle) :
      |g z - f (rectangleApproximation n z)| ≤ C * a ^ n := by
    have hfinite (k : ℕ) :
        |f (rectangleApproximation (n + k) z) - f (rectangleApproximation n z)| ≤
          C * (a ^ n - a ^ (n + k)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.add_succ]
        refine (abs_sub_le _ (f (rectangleApproximation (n + k) z)) _).trans ?_
        have hh := add_le_add (hstep (n + k) z hz) ih
        rw [show C * (a ^ (n + k) - a ^ (n + k + 1)) + C * (a ^ n - a ^ (n + k)) =
          C * (a ^ n - a ^ (n + k + 1)) by ring] at hh
        exact hh
    have hft := (hf z hz).comp (tendsto_add_atTop_nat n)
    apply le_of_tendsto' ((hft.sub tendsto_const_nhds).abs)
    intro k
    simpa only [Function.comp_apply, Nat.add_comm k n] using
      (hfinite k).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hC₀)
  by_cases heq : x = y
  · subst y
    simp [Real.zero_rpow hγ.ne']
  have hd : 0 < dist x y := dist_pos.mpr heq
  have hd₁ : dist x y ≤ 1 := by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨abs_le.mpr ⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩,
      abs_le.mpr ⟨by linarith [hx.2.1, hy.2.2], by linarith [hx.2.2, hy.2.1]⟩⟩
  have ex : ∃ n : ℕ, rectangleMesh (n + 1) < dist x y := by
    have hh : Tendsto rectangleMesh atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact ((hh.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hd)).exists
  let n := Nat.find ex
  have hlo : rectangleMesh (n + 1) < dist x y := Nat.find_spec ex
  have hhi : dist x y ≤ rectangleMesh n := by
    cases hn : n with
    | zero => simpa [hn, rectangleMesh] using hd₁
    | succ k =>
      exact le_of_not_gt (Nat.find_min ex (show k < n by omega))
  have hmid := rectangleApproximation_near (mul_nonneg hA (Real.rpow_nonneg (rectangleMesh_pos n).le γ))
    (hedge n) hx hy hhi
  rw [hpow] at hmid
  have ha : a ^ n ≤ (2 : ℝ) ^ γ * dist x y ^ γ := by
    rw [← rectangleMesh_rpow, ← Real.mul_rpow (by norm_num) dist_nonneg]
    apply Real.rpow_le_rpow (rectangleMesh_pos n).le _ hγ.le
    rw [rectangleMesh_succ] at hlo
    linarith
  have hall : |g x - g y| ≤ (2 * C + 2 * A) * a ^ n := by
    refine (abs_sub_le _ (f (rectangleApproximation n x)) _).trans ?_
    have hb := abs_sub_le (f (rectangleApproximation n x)) (f (rectangleApproximation n y)) (g y)
    rw [abs_sub_comm (f (rectangleApproximation n y)) (g y)] at hb
    linarith [htail n x hx, htail n y hy]
  refine hall.trans ((mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq ?_)
  simp only [rectangleChainingConstant, a, C, div_eq_mul_inv]
  ring

/-- Dyadic chaining for a continuous function on the unit square. -/
theorem abs_sub_le_rectangleChaining {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f unitTimeSpaceRectangle)
    {γ A : ℝ} (hγ : 0 < γ) (hA : 0 ≤ A)
    (hedge : ∀ n (e : RectangleEdge n),
      |f (rectangleEdgeFinish n e) - f (rectangleEdgeStart n e)| ≤ A * rectangleMesh n ^ γ)
    {x y : ℝ × ℝ} (hx : x ∈ unitTimeSpaceRectangle) (hy : y ∈ unitTimeSpaceRectangle) :
    |f x - f y| ≤ rectangleChainingConstant γ * A * dist x y ^ γ := by
  refine abs_sub_le_rectangleChaining_of_tendsto (f := f) (g := f) (fun z hz => ?_) hγ hA hedge hx hy
  have ht₀ : Tendsto (fun k ↦ rectangleApproximation k z) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ dist_rectangleApproximation k hz)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have ht : Tendsto (fun k ↦ rectangleApproximation k z) atTop (𝓝[unitTimeSpaceRectangle] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht₀, Eventually.of_forall fun k ↦ rectangleApproximation_mem k hz⟩
  exact (hf z hz).tendsto.comp ht

end SBM
