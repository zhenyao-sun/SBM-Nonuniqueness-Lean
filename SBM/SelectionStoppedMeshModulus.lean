import SBM.SelectionStoppedSignedProduct
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Finset Set Filter
open scoped Topology

namespace SBM.SelectionStoppedMeshModulus

open SBM.SelectionStoppedSignedProduct

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A nonnegative bracket density and a signed covariation density bounded by
`B` on a time cell give the common cell budget `B (t-s)`. -/
theorem bracket_cell_budget {s t B : ℝ} (hst : s ≤ t) {a c : ℝ → ℝ}
    (ha : Measurable a) (hc : Measurable c)
    (h : ∀ᵐ r ∂volume.restrict (Ioc s t), a r ∈ Icc 0 B ∧ |c r| ≤ B) :
    (∫ r in Ioc s t, a r) ∈ Icc 0 (B*(t-s)) ∧ |∫ r in Ioc s t, c r| ≤ B*(t-s) := by
  have hi : IntegrableOn (fun _ : ℝ => B) (Ioc s t) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hiA : IntegrableOn a (Ioc s t) := hi.mono' ha.aestronglyMeasurable
    (h.mono fun _ hr => (Real.norm_of_nonneg hr.1.1).trans_le hr.1.2)
  have hiC : IntegrableOn (fun r => |c r|) (Ioc s t) := hi.mono'
    (continuous_abs.measurable.comp hc).aestronglyMeasurable
    (h.mono fun _ hr => (Real.norm_of_nonneg (abs_nonneg _)).trans_le hr.2)
  have he : (∫ _ : ℝ in Ioc s t, B) = B*(t-s) := by
    rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hst),mul_comm]
  refine ⟨⟨integral_nonneg_of_ae (h.mono fun _ hr => hr.1.1), ?_⟩, ?_⟩
  · rw [← he]
    exact integral_mono_ae hiA hi (h.mono fun _ hr => hr.1.2)
  · rw [← he]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae hiC hi (h.mono fun _ hr => hr.2))

/-- The deterministic cell budgets telescope on any finite mesh. -/
theorem sum_bracket_cell_budgets (B : ℝ) (t : ℕ → ℝ) (l : ℕ) :
    (∑ i ∈ range l, B*(t (i+1)-t i)) = B*(t l-t 0) := by
  rw [← mul_sum,sum_range_sub]

private noncomputable def cellModulus {K D : ℝ} (p : StoppedMesh P K D)
    (i : ℕ) (ω : Ω) : ℝ :=
  if i < p.length then
    |p.X (i+1) ω-p.X i ω| + |p.Y (i+1) ω-p.Y i ω| + p.budget i/2
  else 0

/-- A measurable modulus computed from the two stopped paths and the deterministic
cell budget. The extra zero entry also covers empty meshes. -/
noncomputable def meshModulus {K D : ℝ} (p : StoppedMesh P K D) (ω : Ω) : ℝ :=
  (range (p.length+1)).sup' nonempty_range_add_one (fun i => cellModulus p i ω)

theorem measurable_meshModulus {K D : ℝ} (p : StoppedMesh P K D) :
    Measurable (meshModulus p) := by
  refine Finset.measurable_range_sup'' (f := cellModulus p) fun i _ => ?_
  change Measurable (fun ω : Ω => cellModulus p i ω)
  by_cases hi : i < p.length
  · have hx (j : ℕ) (hj : j ≤ p.length) : Measurable (p.X j) :=
      (p.X_meas j hj).mono (p.filtration.le _) le_rfl
    have hy (j : ℕ) (hj : j ≤ p.length) : Measurable (p.Y j) :=
      (p.Y_meas j hj).mono (p.filtration.le _) le_rfl
    have hxa := continuous_abs.measurable.comp ((hx _ hi).sub (hx _ hi.le))
    have hya := continuous_abs.measurable.comp ((hy _ hi).sub (hy _ hi.le))
    simpa only [cellModulus,if_pos hi,Function.comp_apply] using
      (hxa.add hya).add_const (p.budget i/2)
  · simpa only [cellModulus,if_neg hi] using (measurable_const (a := (0:ℝ)) : Measurable (fun _ : Ω => (0 : ℝ)))

theorem meshModulus_bound {K D : ℝ} (p : StoppedMesh P K D)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (ω : Ω) :
    meshModulus p ω ∈ Icc 0 (4*K+D/2) := by
  constructor
  · have hi : p.length ∈ range (p.length+1) := mem_range.mpr (Nat.lt_succ_self _)
    have h := le_sup' (f := fun i => cellModulus p i ω) hi
    simpa [cellModulus,meshModulus] using h
  · refine sup'_le _ _ fun i _ => ?_
    by_cases hi : i < p.length
    · have hx := (abs_sub (p.X (i+1) ω) (p.X i ω)).trans
        (add_le_add (p.X_bound _ hi ω) (p.X_bound _ hi.le ω))
      have hy := (abs_sub (p.Y (i+1) ω) (p.Y i ω)).trans
        (add_le_add (p.Y_bound _ hi ω) (p.Y_bound _ hi.le ω))
      have hb := (single_le_sum (fun j hj => p.budget_nonneg j (mem_range.mp hj))
        (mem_range.mpr hi)).trans p.budget_sum
      simp only [cellModulus,if_pos hi]
      linarith only [hx,hy,hb]
    · simpa only [cellModulus,if_neg hi] using (show 0 ≤ 4*K+D/2 by positivity)

theorem increments_le_meshModulus {K D : ℝ} (p : StoppedMesh P K D)
    {i : ℕ} (hi : i < p.length) :
    ∀ᵐ ω ∂P, |p.X (i+1) ω-p.X i ω| ≤ meshModulus p ω ∧
      |p.Y (i+1) ω-p.Y i ω| ≤ meshModulus p ω ∧ |p.M i ω| ≤ meshModulus p ω := by
  filter_upwards [p.drift i hi,p.bracket_bound i hi] with ω hD hb
  have h := le_sup' (f := fun i => cellModulus p i ω)
    (mem_range.mpr (hi.trans (Nat.lt_succ_self _)))
  change cellModulus p i ω ≤ meshModulus p ω at h
  rw [cellModulus,if_pos hi] at h
  have hb₀ := p.budget_nonneg i hi
  have hMA : p.M i ω = (p.X (i+1) ω-p.X i ω)-p.A i ω/2 := by linarith only [hD.1]
  have hA : |p.A i ω/2| ≤ p.budget i/2 := by
    rw [abs_of_nonneg (div_nonneg hb.1.1 (by norm_num))]
    exact div_le_div_of_nonneg_right hb.1.2 (by norm_num)
  refine ⟨?_,?_,?_⟩
  · linarith only [h,abs_nonneg (p.Y (i+1) ω-p.Y i ω),hb₀]
  · linarith only [h,abs_nonneg (p.X (i+1) ω-p.X i ω),hb₀]
  · rw [hMA]
    refine (abs_sub _ _).trans ?_
    linarith only [h,hA,abs_nonneg (p.Y (i+1) ω-p.Y i ω)]

/-- Compact-time continuity and a vanishing deterministic mesh width make the
computed modulus vanish pathwise, whenever the bracket cell budgets vanish. -/
theorem meshModulus_tendsto_of_continuous {K D : ℝ} (p : ℕ → StoppedMesh P K D)
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    {s : Set ℝ} (hs : IsCompact s) (t : ℕ → ℕ → ℝ) {ω : Ω} {x y : ℝ → ℝ}
    (ht : ∀ j i, i ≤ (p j).length → t j i ∈ s)
    (hx : ContinuousOn x s) (hy : ContinuousOn y s)
    (hX : ∀ j i, i ≤ (p j).length → (p j).X i ω = x (t j i))
    (hY : ∀ j i, i ≤ (p j).length → (p j).Y i ω = y (t j i))
    (hwidth : ∀ ε > 0, ∀ᶠ j in atTop, ∀ i < (p j).length, dist (t j (i+1)) (t j i) < ε)
    (hbudget : ∀ ε > 0, ∀ᶠ j in atTop, ∀ i < (p j).length, (p j).budget i < ε) :
    Tendsto (fun j => meshModulus (p j) ω) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨dₓ, hdₓ, hₓ⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hx) (ε/4) (by positivity)
  obtain ⟨dᵧ, hdᵧ, hᵧ⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hy) (ε/4) (by positivity)
  filter_upwards [hwidth dₓ hdₓ,hwidth dᵧ hdᵧ,hbudget (ε/2) (by positivity)] with j hjx hjy hjb
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (meshModulus_bound (p j) hK hD ω).1]
  refine lt_of_le_of_lt (sup'_le _ _ fun i _ => ?_) (show 3*ε/4 < ε by linarith)
  by_cases hi : i < (p j).length
  · have hx' := hₓ _ (ht j (i+1) hi) _ (ht j i hi.le) (hjx i hi)
    have hy' := hᵧ _ (ht j (i+1) hi) _ (ht j i hi.le) (hjy i hi)
    rw [Real.dist_eq] at hx' hy'
    simp only [cellModulus,if_pos hi,hX j (i+1) hi,hX j i hi.le,hY j (i+1) hi,hY j i hi.le]
    linarith only [hx',hy',hjb i hi]
  · simpa only [cellModulus,if_neg hi] using (show 0 ≤ 3*ε/4 by positivity)

/-- The endpoint inequality for exact stopped backward-test meshes of
continuous paths. The bracket-density cap controls the cell budgets, so
neither a vanishing oscillation nor a squared-energy bound is an input. -/
theorem signed_product_lintegral_le_of_continuous_stopped_meshes [IsProbabilityMeasure P]
    {K D B : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k) (hD : ∀ k, 0 ≤ D k) (hB : ∀ k, 0 ≤ B k)
    (p : ∀ k, ℕ → StoppedMesh P (K k) (D k))
    {s : Set ℝ} (hs : IsCompact s) (t : ℕ → ℕ → ℕ → ℝ)
    (ht : ∀ k j i, i ≤ (p k j).length → t k j i ∈ s)
    (hwidth : ∀ k ε, 0 < ε → ∀ᶠ j in atTop, ∀ i < (p k j).length,
      dist (t k j (i+1)) (t k j i) < ε)
    (hsmall : ∀ k j i, i < (p k j).length →
      (p k j).budget i ≤ B k * dist (t k j (i+1)) (t k j i))
    {f g : ℕ → ℝ → Ω → ℝ}
    (hpaths : ∀ k, ∀ᵐ ω ∂P, ContinuousOn (fun r => f k r ω) s ∧
      ContinuousOn (fun r => g k r ω) s ∧
      ∀ j i, i ≤ (p k j).length →
        (p k j).X i ω = f k (t k j i) ω ∧ (p k j).Y i ω = g k (t k j i) ω)
    {X Y : ℕ → Ω → ℝ} {x₀ y₀ x y : Ω → ℝ}
    (hends : ∀ k j, ∀ᵐ ω ∂P, (p k j).X 0 ω = x₀ ω ∧ (p k j).Y 0 ω = y₀ ω ∧
      (p k j).X (p k j).length ω = X k ω ∧ (p k j).Y (p k j).length ω = Y k ω)
    (hY : ∀ k, 0 ≤ᵐ[P] Y k)
    (hstop : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (x ω)) ∧
      Tendsto (fun k => Y k ω) atTop (𝓝 (y ω))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-x ω)*y ω) ∂P) ≤
      ENNReal.ofReal (∫ ω, Real.exp (-x₀ ω)*y₀ ω ∂P) := by
  refine signed_product_lintegral_le_of_stopped_meshes hK hD
    (H := fun k => 4*K k+D k/2) (fun k => by have := hK k; have := hD k; positivity)
    p (δ := fun k j => meshModulus (p k j)) (fun k j => measurable_meshModulus (p k j))
    (fun k j => ae_of_all _ (meshModulus_bound (p k j) (hK k) (hD k))) ?_
    (fun k j _ hi => increments_le_meshModulus (p k j) hi) hends hY hstop
  intro k
  have hb : ∀ ε > 0, ∀ᶠ j in atTop, ∀ i < (p k j).length, (p k j).budget i < ε := by
    intro ε hε
    have hB₀ := hB k
    have hden : 0 < B k+1 := by positivity
    filter_upwards [hwidth k (ε/(B k+1)) (div_pos hε hden)] with j hj i hi
    have hd := (lt_div_iff₀ hden).mp (hj i hi)
    exact (hsmall k j i hi).trans_lt (by linarith only [hd, dist_nonneg (x := t k j (i+1)) (y := t k j i)])
  filter_upwards [hpaths k] with ω hp
  exact meshModulus_tendsto_of_continuous (p k) (hK k) (hD k) hs (t k) (ht k) hp.1 hp.2.1
    (fun j i hi => (hp.2.2 j i hi).1) (fun j i hi => (hp.2.2 j i hi).2) (hwidth k) hb

end SBM.SelectionStoppedMeshModulus
