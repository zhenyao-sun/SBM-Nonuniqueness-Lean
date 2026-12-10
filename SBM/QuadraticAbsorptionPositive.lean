import SBM.AbsorptionDamping
import SBM.QuadraticAbsorptionSolution

open MeasureTheory Set

namespace SBM

theorem heatDuhamel_const_mul (g : ℝ × ℝ → ℝ) (C a s x : ℝ) :
    heatDuhamel (fun p => C * g p) a s x = C * heatDuhamel g a s x := by
  simp_rw [heatDuhamel, heatFlow_const_mul, integral_const_mul]

private theorem quadraticAbsorptionMap_eq_mildHeat (f : ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (a s x : ℝ) :
    quadraticAbsorptionMap f u a s x =
      heatFlow f (s - a) x + heatDuhamel (fun p => -(1 / 2 : ℝ) * u p ^ 2) a s x := by
  rw [quadraticAbsorptionMap, heatDuhamel_const_mul]
  ring

/-- The quadratic mild evolution restarts at an intermediate time, for any
bounded measurable candidate satisfying the mild identity. -/
theorem quadraticAbsorption_restart {f : ℝ → ℝ} (hf : Measurable f)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u) {a c s M R : ℝ} (hac : a ≤ c) (hcs : c ≤ s)
    (hM : ∀ y, |f y| ≤ M) (hR : ∀ v ∈ Ioo a s, ∀ y, |u (v, y)| ≤ R)
    (hc : ∀ y, u (c, y) = quadraticAbsorptionMap f u a c y)
    (hs : ∀ y, u (s, y) = quadraticAbsorptionMap f u a s y) (x : ℝ) :
    u (s, x) = quadraticAbsorptionMap (fun y => u (c, y)) u c s x := by
  simp only [quadraticAbsorptionMap_eq_mildHeat] at hc hs ⊢
  apply mildHeat_restart hf ((hu.pow_const 2).const_mul (-(1 / 2 : ℝ))) hac hcs hM
    (N := (1 / 2) * R ^ 2) ?_ hc hs
  intro v hv y
  rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (sq_nonneg (u (v, y))), ← sq_abs (u (v, y))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hR v hv y) 2) (by norm_num)

/-- Positivity of a bounded quadratic mild solution on a short slab for
nonnegative data. This uses constant damping of the associated linear
equation with bounded signed killing `u/2`. -/
theorem quadraticAbsorption_nonneg_short {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ y, 0 ≤ f y) {u : ℝ × ℝ → ℝ} (hu : Measurable u)
    {a T M R : ℝ} (haT : a ≤ T) (hR : 0 < R) (hshort : R * (T - a) < 1)
    (hM : ∀ y, |f y| ≤ M) (hB : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), |u p| ≤ R)
    (hEq : ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), u p = quadraticAbsorptionMap f u a p.1 p.2) :
    ∀ s ∈ Icc a T, ∀ x, 0 ≤ u (s, x) := by
  let κ := R / 2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let c : ℝ × ℝ → ℝ := fun p => u p / 2
  let g : ℝ × ℝ → ℝ := fun p => -(1 / 2 : ℝ) * u p ^ 2
  have hg : Measurable g := (hu.pow_const 2).const_mul _
  have hfrac : (1 - Real.exp (κ * (a - T))) / κ ≤ T - a := by
    apply (div_le_iff₀ hκ).mpr
    nlinarith [Real.add_one_le_exp (κ * (a - T))]
  have hsmall : R * ((1 - Real.exp (κ * (a - T))) / κ) < 1 :=
    (mul_le_mul_of_nonneg_left hfrac hR.le).trans_lt hshort
  refine mildHeat_nonneg_of_dampedKilling hf hf₀ hu hg (c := c) haT hκ hR.le
    (N := (1 / 2) * R ^ 2) (by positivity) hsmall hM
    (fun v hv y => hB (v, y) ⟨hv, mem_univ _⟩) ?_ ?_ ?_ ?_
  · intro v hv y
    have hb := hB (v, y) ⟨⟨hv.1.le, hv.2.le⟩, mem_univ _⟩
    dsimp only [g]
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg (u (v, y))), ← sq_abs (u (v, y))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) (by norm_num)
  · intro v hv y
    simpa only [quadraticAbsorptionMap_eq_mildHeat, g] using hEq (v, y) ⟨hv, mem_univ _⟩
  · intro v hv y
    have hb := abs_le.mp (hB (v, y) ⟨⟨hv.1.le, hv.2.le⟩, mem_univ _⟩)
    constructor <;> dsimp [c, κ] <;> linarith [hb.1, hb.2]
  · intro v hv y
    dsimp only [g, c]
    apply le_of_eq
    ring

/-- Local existence and the pointwise free-heat upper bound for nonnegative
bounded initial data. -/
theorem exists_quadraticAbsorption_nonneg_short {f : ℝ → ℝ} (hf : Measurable f)
    (hf₀ : ∀ y, 0 ≤ f y) {a T M R : ℝ} (haT : a ≤ T) (hR : 0 < R)
    (hshort : R * (T - a) < 1) (hball : M + R ^ 2 * (T - a) / 2 ≤ R)
    (hM : ∀ y, |f y| ≤ M) :
    ∃ u : ℝ × ℝ → ℝ, Measurable u ∧
      ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ), 0 ≤ u p ∧ u p ≤ heatFlow f (p.1 - a) p.2 ∧
        u p = quadraticAbsorptionMap f u a p.1 p.2 := by
  obtain ⟨u, hu, hB, hEq⟩ := exists_quadraticAbsorption_short hf haT hR.le hshort hball hM
  refine ⟨u, hu, fun p hp => ⟨?_, ?_, hEq p hp⟩⟩
  · exact quadraticAbsorption_nonneg_short hf hf₀ hu haT hR hshort hM (fun p _ => hB p)
      hEq p.1 hp.1 p.2
  · exact (hEq p hp).le.trans (quadraticAbsorptionMap_le_heatFlow f u a p.1 p.2)

theorem quadraticAbsorptionMap_congr_source (f : ℝ → ℝ) {u v : ℝ × ℝ → ℝ}
    {a s : ℝ} (heq : ∀ r ∈ Ioo a s, ∀ y, u (r, y) = v (r, y)) (x : ℝ) :
    quadraticAbsorptionMap f u a s x = quadraticAbsorptionMap f v a s x := by
  have hd : heatDuhamel (fun p => u p ^ 2) a s x = heatDuhamel (fun p => v p ^ 2) a s x := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only
    rw [show (fun y => u (r, y) ^ 2) = (fun y => v (r, y) ^ 2) from
      funext fun y => by rw [heq r hr y]]
  rw [quadraticAbsorptionMap, quadraticAbsorptionMap, hd]

private theorem quadraticAbsorptionMap_compose {f : ℝ → ℝ} (hf : Measurable f)
    {u : ℝ × ℝ → ℝ} (hu : Measurable u) {a c s M R : ℝ} (hac : a ≤ c) (hcs : c ≤ s)
    (hM : ∀ y, |f y| ≤ M) (hR : ∀ v ∈ Ioo a s, ∀ y, |u (v, y)| ≤ R) (x : ℝ) :
    quadraticAbsorptionMap f u a s x =
      quadraticAbsorptionMap (quadraticAbsorptionMap f u a c) u c s x := by
  let g : ℝ × ℝ → ℝ := fun p => -(1 / 2 : ℝ) * u p ^ 2
  have hg : Measurable g := (hu.pow_const 2).const_mul _
  have hNg : ∀ v ∈ Ioo a s, ∀ y, |g (v, y)| ≤ (1 / 2) * R ^ 2 := by
    intro v hv y
    dsimp only [g]
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg (u (v, y))), ← sq_abs (u (v, y))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hR v hv y) 2) (by norm_num)
  let z : ℝ × ℝ → ℝ := fun p => heatFlow f (p.1 - a) p.2 + heatDuhamel g a p.1 p.2
  have h := mildHeat_restart hf hg (u := z) hac hcs hM hNg (fun _ => rfl) (fun _ => rfl) x
  have he : quadraticAbsorptionMap f u a c =
      fun y => heatFlow f (c - a) y + heatDuhamel g a c y :=
    funext (quadraticAbsorptionMap_eq_mildHeat f u a c)
  rw [show quadraticAbsorptionMap (quadraticAbsorptionMap f u a c) u c s x =
    heatFlow (quadraticAbsorptionMap f u a c) (s - c) x + heatDuhamel g c s x from
      quadraticAbsorptionMap_eq_mildHeat _ _ _ _ _, he]
  rw [quadraticAbsorptionMap_eq_mildHeat f u a s]
  exact h

/-- Nonnegative bounded data give a nonnegative mild solution on every
finite forward slab, with the same bound as the initial data. -/
theorem exists_quadraticAbsorption_nonneg_finite {f : ℝ → ℝ} (hf : Measurable f)
    {a T M : ℝ} (hM : ∀ y, f y ∈ Icc 0 M) :
    ∃ u : ℝ × ℝ → ℝ, Measurable u ∧
      ∀ p ∈ Icc a T ×ˢ (univ : Set ℝ),
        u p ∈ Icc 0 M ∧ u p = quadraticAbsorptionMap f u a p.1 p.2 := by
  let R := 2 * max 1 M
  have hR : 0 < R := by dsimp [R]; positivity
  let δ := 1 / (4 * R)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδR : R * δ = 1 / 4 := by dsimp [δ]; field_simp [hR.ne']
  have hshort : R * δ < 1 := by rw [hδR]; norm_num
  have hMR : M ≤ R / 2 := by
    have h := le_max_right 1 M
    dsimp [R]
    linarith
  have hball : M + R ^ 2 * δ / 2 ≤ R := by
    have he : R ^ 2 * δ / 2 = R / 8 := by
      calc
        _ = R * (R * δ) / 2 := by ring
        _ = _ := by rw [hδR]; ring
    rw [he]
    linarith
  have hMabs (y : ℝ) : |f y| ≤ M := by
    rw [abs_of_nonneg (hM y).1]
    exact (hM y).2
  let t : ℕ → ℝ := fun n => a + (n : ℝ) * δ
  have ht (n : ℕ) : a ≤ t n := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hδ.le)
  have hsucc (n : ℕ) : t (n + 1) = t n + δ := by simp [t, Nat.cast_succ, add_mul, add_assoc]
  have hex (n : ℕ) :
      ∃ u : ℝ × ℝ → ℝ, Measurable u ∧
        ∀ p ∈ Icc a (t n) ×ˢ (univ : Set ℝ),
          u p ∈ Icc 0 M ∧ u p = quadraticAbsorptionMap f u a p.1 p.2 := by
    induction n with
    | zero =>
      refine ⟨fun p => f p.2, hf.comp measurable_snd, fun p hp => ⟨hM p.2, ?_⟩⟩
      have hz : p.1 = a := le_antisymm (by simpa [t] using hp.1.2) hp.1.1
      simp [hz, quadraticAbsorptionMap, heatDuhamel, heatFlow]
    | succ n ih =>
      obtain ⟨u, hu, hU⟩ := ih
      let c := t n
      let d := t (n + 1)
      have hcd_eq : d - c = δ := by change t (n + 1) - t n = δ; rw [hsucc]; ring
      have hcd : c ≤ d := sub_nonneg.mp (hcd_eq ▸ hδ.le)
      let f' : ℝ → ℝ := fun y => u (c, y)
      have hf' : Measurable f' := hu.comp (measurable_const.prodMk measurable_id)
      have hMf' (y : ℝ) : f' y ∈ Icc 0 M := (hU (c, y) ⟨⟨ht n, le_rfl⟩, mem_univ _⟩).1
      have hfabs (y : ℝ) : |f' y| ≤ M := by
        rw [abs_of_nonneg (hMf' y).1]
        exact (hMf' y).2
      obtain ⟨v, hv, hV⟩ := exists_quadraticAbsorption_nonneg_short hf' (fun y => (hMf' y).1)
        hcd hR (by rwa [hcd_eq]) (by rwa [hcd_eq]) hfabs
      let w : ℝ × ℝ → ℝ := fun p => if p.1 ≤ c then u p else v p
      have hw : Measurable w :=
        Measurable.ite (measurableSet_le measurable_fst measurable_const) hu hv
      have hwB (p : ℝ × ℝ) (hp : p ∈ Icc a d ×ˢ (univ : Set ℝ)) : w p ∈ Icc 0 M := by
        by_cases hpc : p.1 ≤ c
        · simpa only [w, if_pos hpc] using (hU p ⟨⟨hp.1.1, hpc⟩, hp.2⟩).1
        · have hCp : p ∈ Icc c d ×ˢ (univ : Set ℝ) := ⟨⟨le_of_not_ge hpc, hp.1.2⟩, hp.2⟩
          have hB := hV p hCp
          refine ⟨by simpa only [w, if_neg hpc] using hB.1, ?_⟩
          have hupper : v p ≤ M := hB.2.1.trans
            ((le_abs_self _).trans (abs_heatFlow_le hf' hfabs _ _))
          simpa only [w, if_neg hpc] using hupper
      refine ⟨w, hw, fun p hp => ⟨hwB p hp, ?_⟩⟩
      have huhist {s : ℝ} (hsc : s ≤ c) (x : ℝ) :
          quadraticAbsorptionMap f u a s x = quadraticAbsorptionMap f w a s x := by
        apply quadraticAbsorptionMap_congr_source
        intro r hr y
        exact (if_pos (hr.2.le.trans hsc)).symm
      by_cases hpc : p.1 ≤ c
      · exact (if_pos hpc).trans ((hU p ⟨⟨hp.1.1, hpc⟩, hp.2⟩).2.trans (huhist hpc p.2))
      · have hCp : p ∈ Icc c d ×ˢ (univ : Set ℝ) := ⟨⟨le_of_not_ge hpc, hp.1.2⟩, hp.2⟩
        have hfc : f' = quadraticAbsorptionMap f w a c := by
          funext y
          exact ((hU (c, y) ⟨⟨ht n, le_rfl⟩, mem_univ _⟩).2).trans (huhist le_rfl y)
        have hvis : quadraticAbsorptionMap f' v c p.1 p.2 =
            quadraticAbsorptionMap f' w c p.1 p.2 := by
          apply quadraticAbsorptionMap_congr_source
          intro r hr y
          exact (if_neg (not_le_of_gt hr.1)).symm
        have hbound (r : ℝ) (hr : r ∈ Ioo a p.1) (y : ℝ) : |w (r, y)| ≤ M := by
          have hh := hwB (r, y) ⟨⟨hr.1.le, hr.2.le.trans hp.1.2⟩, mem_univ _⟩
          rw [abs_of_nonneg hh.1]
          exact hh.2
        calc
          _ = v p := if_neg hpc
          _ = quadraticAbsorptionMap f' v c p.1 p.2 := (hV p hCp).2.2
          _ = _ := by
            rw [hvis, hfc]
            exact (quadraticAbsorptionMap_compose hf hw (ht n) (le_of_not_ge hpc) hMabs hbound _).symm
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - a) / δ)
  have hTn : T ≤ t n := by
    have h := (div_lt_iff₀ hδ).mp hn
    dsimp [t]
    linarith
  obtain ⟨u, hu, hU⟩ := hex n
  exact ⟨u, hu, fun p hp => hU p ⟨⟨hp.1.1, hp.1.2.trans hTn⟩, hp.2⟩⟩

end SBM
