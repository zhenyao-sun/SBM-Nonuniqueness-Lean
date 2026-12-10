import SBM.SelectionSignedMeshEnergy
import SBM.SelectionSignedProductLimit

open MeasureTheory Finset Filter Set
open scoped ENNReal Topology

namespace SBM.SelectionStoppedSignedProduct

open SBM.SelectionSignedMeshEnergy SBM.SelectionSignedProductPartitions SBM.SelectionSignedProductLimit

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω}

/-- The actual data needed on a stopped mesh. `M` and `N` are the
martingale increments and `A` and `C` are the bracket and covariation
increments. The deterministic budget bounds their respective absolute variations. -/
structure StoppedMesh (P : Measure Ω) (K D : ℝ) where
  length : ℕ
  filtration : Filtration ℕ m₀
  X : ℕ → Ω → ℝ
  Y : ℕ → Ω → ℝ
  M : ℕ → Ω → ℝ
  N : ℕ → Ω → ℝ
  A : ℕ → Ω → ℝ
  C : ℕ → Ω → ℝ
  budget : ℕ → ℝ
  budget_nonneg : ∀ i < length, 0 ≤ budget i
  budget_sum : ∑ i ∈ range length, budget i ≤ D
  X_meas : ∀ i ≤ length, Measurable[filtration i] (X i)
  Y_meas : ∀ i ≤ length, Measurable[filtration i] (Y i)
  M_meas : ∀ i < length, Measurable[filtration (i+1)] (M i)
  N_meas : ∀ i < length, Measurable (N i)
  A_meas : ∀ i < length, Measurable (A i)
  C_meas : ∀ i < length, Measurable (C i)
  X_bound : ∀ i ≤ length, ∀ ω, |X i ω| ≤ K
  Y_bound : ∀ i ≤ length, ∀ ω, |Y i ω| ≤ K
  bracket_bound : ∀ i < length, ∀ᵐ ω ∂P, A i ω ∈ Icc 0 (budget i) ∧ |C i ω| ≤ budget i
  drift : ∀ i < length, ∀ᵐ ω ∂P, X (i+1) ω-X i ω = M i ω+A i ω/2 ∧
    Y (i+1) ω-Y i ω = N i ω+C i ω
  martingale : ∀ i < length, (P[M i|filtration i] =ᵐ[P] 0) ∧ (P[N i|filtration i] =ᵐ[P] 0)
  bracket : ∀ i < length, (P[(fun ω => M i ω^2-A i ω)|filtration i] =ᵐ[P] 0) ∧
    (P[(fun ω => M i ω*N i ω-C i ω)|filtration i] =ᵐ[P] 0)

namespace StoppedMesh

variable {K D : ℝ} (p : StoppedMesh P K D)

private theorem budget_le {i : ℕ} (hi : i < p.length) : p.budget i ≤ D :=
  (Finset.single_le_sum (fun j h => p.budget_nonneg j (mem_range.mp h)) (mem_range.mpr hi)).trans
    p.budget_sum

private theorem abs_sub_X {i : ℕ} (hi : i < p.length) (ω : Ω) :
    |p.X (i+1) ω-p.X i ω| ≤ 2*K :=
  (abs_sub _ _).trans (by linarith only [p.X_bound (i+1) hi ω,p.X_bound i hi.le ω])

private theorem abs_sub_Y {i : ℕ} (hi : i < p.length) (ω : Ω) :
    |p.Y (i+1) ω-p.Y i ω| ≤ 2*K :=
  (abs_sub _ _).trans (by linarith only [p.Y_bound (i+1) hi ω,p.Y_bound i hi.le ω])

private theorem increments_bounded {i : ℕ} (hi : i < p.length) :
    ∀ᵐ ω ∂P, |p.M i ω| ≤ 2*K+D/2 ∧ |p.N i ω| ≤ 2*K+D := by
  filter_upwards [p.drift i hi,p.bracket_bound i hi] with ω hd hb
  have h₁ : p.M i ω = (p.X (i+1) ω-p.X i ω)-p.A i ω/2 := by linarith only [hd.1]
  have h₂ : p.N i ω = (p.Y (i+1) ω-p.Y i ω)-p.C i ω := by linarith only [hd.2]
  have ha : |p.A i ω/2| ≤ D/2 := by
    rw [abs_of_nonneg (div_nonneg hb.1.1 (by norm_num))]
    exact div_le_div_of_nonneg_right (hb.1.2.trans (p.budget_le hi)) (by norm_num)
  constructor
  · rw [h₁]
    exact (abs_sub _ _).trans (add_le_add (p.abs_sub_X hi ω) ha)
  · rw [h₂]
    exact (abs_sub _ _).trans (add_le_add (p.abs_sub_Y hi ω) (hb.2.trans (p.budget_le hi)))

/-- Adding one absorbs the deterministic bracket-variation terms in the Taylor error. -/
noncomputable def energy (ω : Ω) : ℝ := squaredMeshEnergy p.M p.length ω+1

theorem energy_nonneg (ω : Ω) : 0 ≤ p.energy ω :=
  add_nonneg (squaredMeshEnergy_nonneg _ _ _) zero_le_one

/-- The stopped mesh energy is uniformly in `L²` from the bracket budget and
the stopping bounds, without postulating a uniform moment of the mesh sum. -/
theorem energy_second_moment [IsProbabilityMeasure P] (hD : 0 ≤ D) :
    MemLp p.energy 2 P ∧
    (∫ ω, p.energy ω^2 ∂P) ≤ 2*((2*K+D/2)^2+2*D)*D+2 := by
  have h := squaredMeshEnergy_second_moment_le p.filtration hD p.budget_nonneg
    p.budget_sum p.M_meas p.A_meas (fun i hi => (p.increments_bounded hi).mono fun _ hw => hw.1)
    (fun i hi => (p.bracket_bound i hi).mono fun _ hw => hw.1) (fun i hi => (p.bracket i hi).1)
  let S := squaredMeshEnergy p.M p.length
  have he : MemLp p.energy 2 P := h.1.add (memLp_const (1 : ℝ))
  have hiS := (memLp_two_iff_integrable_sq h.1.1).mp h.1
  have hiE := (memLp_two_iff_integrable_sq he.1).mp he
  refine ⟨he, (integral_mono hiE ((hiS.const_mul 2).add (integrable_const 2)) (fun ω => ?_)).trans ?_⟩
  · change (S ω+1)^2 ≤ 2*S ω^2+2
    nlinarith only [sq_nonneg (S ω-1)]
  · change (∫ ω, 2*S ω^2+2 ∂P) ≤ _
    rw [integral_add (hiS.const_mul 2) (integrable_const 2),integral_const_mul]
    simp only [integral_const,measureReal_univ_eq_one,one_smul]
    linarith only [h.2]

private theorem bracket_sums :
    ∀ᵐ ω ∂P, (∑ i ∈ range p.length, |p.A i ω|) ≤ D ∧
      (∑ i ∈ range p.length, |p.C i ω|) ≤ D ∧
      (∑ i ∈ range p.length, (p.X (i+1) ω-p.X i ω)^2) ≤
        2*squaredMeshEnergy p.M p.length ω+D^2/2 := by
  have hall : ∀ᵐ ω ∂P, ∀ i ∈ range p.length,
      (p.A i ω ∈ Icc 0 (p.budget i) ∧ |p.C i ω| ≤ p.budget i) ∧
      (p.X (i+1) ω-p.X i ω = p.M i ω+p.A i ω/2 ∧
        p.Y (i+1) ω-p.Y i ω = p.N i ω+p.C i ω) :=
    (ae_ball_iff (range p.length).finite_toSet.countable).mpr fun i hi =>
      (p.bracket_bound i (mem_range.mp hi)).and (p.drift i (mem_range.mp hi))
  filter_upwards [hall] with ω hω
  refine ⟨(sum_le_sum fun i hi => ?_).trans p.budget_sum,
    (sum_le_sum fun i hi => (hω i hi).1.2).trans p.budget_sum, ?_⟩
  · rw [abs_of_nonneg (hω i hi).1.1.1]
    exact (hω i hi).1.1.2
  · have hDA : ∀ i ∈ range p.length, p.A i ω^2 ≤ D*p.budget i := by
      intro i hi
      have h := (hω i hi).1.1
      rw [pow_two]
      exact mul_le_mul (h.2.trans (p.budget_le (mem_range.mp hi))) h.2 h.1
        (h.1.trans (h.2.trans (p.budget_le (mem_range.mp hi))))
    have hD : 0 ≤ D := (sum_nonneg fun i hi => p.budget_nonneg i (mem_range.mp hi)).trans p.budget_sum
    calc
      _ ≤ ∑ i ∈ range p.length, (2*p.M i ω^2+D*p.budget i/2) := by
        refine sum_le_sum fun i hi => ?_
        rw [(hω i hi).2.1]
        nlinarith only [sq_nonneg (p.M i ω-p.A i ω/2),hDA i hi]
      _ ≤ 2*squaredMeshEnergy p.M p.length ω+D^2/2 := by
        rw [sum_add_distrib,← mul_sum,← sum_div,← mul_sum,squaredMeshEnergy]
        exact add_le_add_left (div_le_div_of_nonneg_right
          (by simpa only [pow_two] using mul_le_mul_of_nonneg_left p.budget_sum hD) (by norm_num)) _

/-- Bound the single-mesh expected exponential-product error by its modulus
times the energy whose second moment was just obtained from the bracket. -/
theorem product_error_le [IsProbabilityMeasure P] (hK : 0 ≤ K) (hD : 0 ≤ D)
    {δ : Ω → ℝ} {H : ℝ} (hH : 0 ≤ H) (hδ : Measurable δ)
    (hδb : ∀ᵐ ω ∂P, δ ω ∈ Icc 0 H)
    (hosc : ∀ i < p.length, ∀ᵐ ω ∂P, |p.X (i+1) ω-p.X i ω| ≤ δ ω ∧
      |p.Y (i+1) ω-p.Y i ω| ≤ δ ω ∧ |p.M i ω| ≤ δ ω) :
    |(∫ ω, Real.exp (-p.X p.length ω)*p.Y p.length ω ∂P) -
      ∫ ω, Real.exp (-p.X 0 ω)*p.Y 0 ω ∂P| ≤
      (Real.exp K*((K*Real.exp H+1)*(2+D^2/2)+(K+2)*D)) *
        ∫ ω, δ ω*p.energy ω ∂P := by
  let U (i : ℕ) (ω : Ω) := p.X (i+1) ω-p.X i ω
  let R (i : ℕ) (ω : Ω) := Real.exp K * δ ω *
    ((K*Real.exp (δ ω)+1)*U i ω^2+(K+1)*|p.A i ω|+|p.C i ω|)
  have hU (i : ℕ) (hi : i < p.length) : Measurable (U i) :=
    ((p.X_meas (i+1) hi).mono (p.filtration.le _) le_rfl).sub
      ((p.X_meas i hi.le).mono (p.filtration.le _) le_rfl)
  have hI (i : ℕ) (hi : i < p.length) :
      Integrable (p.M i) P ∧ Integrable (p.N i) P ∧ Integrable (fun ω => p.M i ω^2-p.A i ω) P ∧
      Integrable (fun ω => p.M i ω*p.N i ω-p.C i ω) P := by
    have hm := (p.M_meas i hi).mono (p.filtration.le _) le_rfl
    have hn := p.N_meas i hi
    have hb := p.increments_bounded hi
    refine ⟨Integrable.of_bound hm.aestronglyMeasurable (2*K+D/2) ?_,
      Integrable.of_bound hn.aestronglyMeasurable (2*K+D) ?_,
      Integrable.of_bound ((hm.pow_const 2).sub (p.A_meas i hi)).aestronglyMeasurable
        ((2*K+D/2)^2+D) ?_,
      Integrable.of_bound ((hm.mul hn).sub (p.C_meas i hi)).aestronglyMeasurable
        ((2*K+D/2)*(2*K+D)+D) ?_⟩
    · exact hb.mono fun _ hw => hw.1
    · exact hb.mono fun _ hw => hw.2
    · filter_upwards [hb,p.bracket_bound i hi] with ω hm' hA
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hm'.1 2
      · rw [abs_of_nonneg hA.1.1]
        exact hA.1.2.trans (p.budget_le hi)
    · filter_upwards [hb,p.bracket_bound i hi] with ω hm' hA
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (by
        rw [abs_mul]
        exact mul_le_mul hm'.1 hm'.2 (abs_nonneg _) (by positivity)) (hA.2.trans (p.budget_le hi)))
  let J := K*Real.exp H+1
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hR (i : ℕ) (hi : i < p.length) : Integrable (R i) P := by
    have hm : Measurable (R i) := by
      have hu := hU i hi
      have ha := p.A_meas i hi
      have hc := p.C_meas i hi
      dsimp only [R]
      fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable
      (Real.exp K*H*(J*(2*K)^2+(K+1)*D+D)) ?_
    filter_upwards [hδb,p.bracket_bound i hi] with ω hd hb
    have hδ₀ : 0 ≤ δ ω := hd.1
    have hnon : 0 ≤ R i ω := by dsimp [R]; positivity
    rw [Real.norm_of_nonneg hnon]
    have hu : U i ω^2 ≤ (2*K)^2 := by
      rw [← sq_abs (U i ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (p.abs_sub_X hi ω) 2
    have hJ' : K*Real.exp (δ ω)+1 ≤ J :=
      add_le_add_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd.2) hK) 1
    have hA : |p.A i ω| ≤ D := by
      rw [abs_of_nonneg hb.1.1]
      exact hb.1.2.trans (p.budget_le hi)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd.2 (Real.exp_pos _).le)
      (add_le_add (add_le_add (mul_le_mul hJ' hu (sq_nonneg _) hJ)
        (mul_le_mul_of_nonneg_left hA (by positivity))) (hb.2.trans (p.budget_le hi)))
      (by positivity) (by positivity)
  have hh := abs_integral_signed_product_partition_le p.filtration p.X_meas p.Y_meas
    p.X_bound p.Y_bound p.drift (δ := fun _ => δ) hosc hI
    (fun i hi => ⟨(p.martingale i hi).1,(p.martingale i hi).2,(p.bracket i hi).1,(p.bracket i hi).2⟩)
    hR
  refine hh.trans ?_
  change (∑ i ∈ range p.length, ∫ ω, R i ω ∂P) ≤ _
  rw [← integral_finset_sum _ (fun i hi => hR i (mem_range.mp hi))]
  let B := J*(2+D^2/2)+(K+2)*D
  have hδ₂ : MemLp δ 2 P := memLp_of_bounded hδb hδ.aestronglyMeasurable 2
  have hprod : Integrable (fun ω => δ ω*p.energy ω) P := hδ₂.integrable_mul (p.energy_second_moment hD).1
  rw [← integral_const_mul]
  refine integral_mono_ae (integrable_finset_sum _ fun i hi => hR i (mem_range.mp hi))
    (hprod.const_mul _) ?_
  filter_upwards [hδb,p.bracket_sums] with ω hd hs
  have hlocal := signed_product_mesh_remainder_le (l := p.length) hK hd.2
    (fun i => U i ω) (fun i => p.A i ω) (fun i => p.C i ω) (fun _ => δ ω)
    (fun _ _ => hd.1) (fun _ _ => le_rfl)
  refine hlocal.trans ?_
  have hs' : J*(∑ i ∈ range p.length, U i ω^2)+(K+1)*(∑ i ∈ range p.length, |p.A i ω|)+
      ∑ i ∈ range p.length, |p.C i ω| ≤ B*p.energy ω := by
    have hE := squaredMeshEnergy_nonneg p.M p.length ω
    calc
      _ ≤ J*(2*squaredMeshEnergy p.M p.length ω+D^2/2)+(K+1)*D+D :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs.2.2 hJ)
          (mul_le_mul_of_nonneg_left hs.1 (by positivity))) hs.2.1
      _ ≤ _ := by
        dsimp [B,energy]
        have h1 := mul_nonneg hJ (mul_nonneg (sq_nonneg D) hE)
        have h2 := mul_nonneg hD hE
        have h3 := mul_nonneg hK h2
        nlinarith only [h1,h2,h3,hJ]
  change Real.exp K * δ ω *
    (J*(∑ i ∈ range p.length, U i ω^2)+(K+1)*(∑ i ∈ range p.length, |p.A i ω|)+
      ∑ i ∈ range p.length, |p.C i ω|) ≤ (Real.exp K*B)*(δ ω*p.energy ω)
  exact (mul_le_mul_of_nonneg_left hs' (mul_nonneg (Real.exp_pos _).le hd.1)).trans_eq (by ring)

private theorem product_integrable [IsProbabilityMeasure P] {i : ℕ} (hi : i ≤ p.length) :
    Integrable (fun ω => Real.exp (-p.X i ω)*p.Y i ω) P := by
  have hx := (p.X_meas i hi).mono (p.filtration.le _) le_rfl
  have hy := (p.Y_meas i hi).mono (p.filtration.le _) le_rfl
  have hm := (Real.continuous_exp.measurable.comp hx.neg).mul hy
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp K*K) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr ((neg_le_abs _).trans (p.X_bound i hi ω)))
    (p.Y_bound i hi ω) (abs_nonneg _) (Real.exp_pos _).le

end StoppedMesh

/-- Stopped endpoint expectations agree once the mesh modulus tends to zero.
All integrability and the uniform second moment of mesh energy follow from
the exact localized bracket and covariation inputs. -/
theorem integral_stopped_signed_product_eq [IsProbabilityMeasure P] {K D H : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (p : ℕ → StoppedMesh P K D) {δ : ℕ → Ω → ℝ}
    (hδ : ∀ j, Measurable (δ j)) (hδb : ∀ j, ∀ᵐ ω ∂P, δ j ω ∈ Icc 0 H)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun j => δ j ω) atTop (𝓝 0))
    (hosc : ∀ j i, i < (p j).length → ∀ᵐ ω ∂P,
      |(p j).X (i+1) ω-(p j).X i ω| ≤ δ j ω ∧
      |(p j).Y (i+1) ω-(p j).Y i ω| ≤ δ j ω ∧ |(p j).M i ω| ≤ δ j ω)
    {x₀ y₀ x₁ y₁ : Ω → ℝ}
    (hends : ∀ j, ∀ᵐ ω ∂P, (p j).X 0 ω = x₀ ω ∧ (p j).Y 0 ω = y₀ ω ∧
      (p j).X (p j).length ω = x₁ ω ∧ (p j).Y (p j).length ω = y₁ ω) :
    (∫ ω, Real.exp (-x₁ ω)*y₁ ω ∂P) = ∫ ω, Real.exp (-x₀ ω)*y₀ ω ∂P := by
  refine integral_eq_of_bounded_mesh_oscillation (D := H)
    (K := Real.exp K*((K*Real.exp H+1)*(2+D^2/2)+(K+2)*D))
    (fun j => memLp_of_bounded (hδb j) (hδ j).aestronglyMeasurable 2)
    (fun j => ((p j).energy_second_moment hD).1)
    (fun j => (hδb j).mono fun _ hw => hw.1)
    (fun j => ae_of_all _ (p j).energy_nonneg)
    (fun j => (hδb j).mono fun _ hw => (abs_of_nonneg hw.1).trans_le hw.2)
    (fun j => ((p j).energy_second_moment hD).2) hlim ?_
  intro j
  have h₀ : (∫ ω, Real.exp (-(p j).X 0 ω)*(p j).Y 0 ω ∂P) =
      ∫ ω, Real.exp (-x₀ ω)*y₀ ω ∂P :=
    integral_congr_ae ((hends j).mono fun ω hw => by simp only [hw.1,hw.2.1])
  have h₁ : (∫ ω, Real.exp (-(p j).X (p j).length ω)*(p j).Y (p j).length ω ∂P) =
      ∫ ω, Real.exp (-x₁ ω)*y₁ ω ∂P :=
    integral_congr_ae ((hends j).mono fun ω hw => by simp only [hw.2.2.1,hw.2.2.2])
  rw [← h₀,← h₁]
  exact (p j).product_error_le hK hD hH (hδ j) (hδb j) (hosc j)

/-- The signed-product inequality from exact stopped meshes, their
vanishing oscillation and almost-sure convergence as localization is removed. -/
theorem signed_product_lintegral_le_of_stopped_meshes [IsProbabilityMeasure P]
    {K D H : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k) (hD : ∀ k, 0 ≤ D k) (hH : ∀ k, 0 ≤ H k)
    (p : ∀ k, ℕ → StoppedMesh P (K k) (D k)) {δ : ℕ → ℕ → Ω → ℝ}
    (hδ : ∀ k j, Measurable (δ k j)) (hδb : ∀ k j, ∀ᵐ ω ∂P, δ k j ω ∈ Icc 0 (H k))
    (hlim : ∀ k, ∀ᵐ ω ∂P, Tendsto (fun j => δ k j ω) atTop (𝓝 0))
    (hosc : ∀ k j i, i < (p k j).length → ∀ᵐ ω ∂P,
      |(p k j).X (i+1) ω-(p k j).X i ω| ≤ δ k j ω ∧
      |(p k j).Y (i+1) ω-(p k j).Y i ω| ≤ δ k j ω ∧ |(p k j).M i ω| ≤ δ k j ω)
    {X Y : ℕ → Ω → ℝ} {x₀ y₀ x y : Ω → ℝ}
    (hends : ∀ k j, ∀ᵐ ω ∂P, (p k j).X 0 ω = x₀ ω ∧ (p k j).Y 0 ω = y₀ ω ∧
      (p k j).X (p k j).length ω = X k ω ∧ (p k j).Y (p k j).length ω = Y k ω)
    (hY : ∀ k, 0 ≤ᵐ[P] Y k)
    (hstop : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (x ω)) ∧
      Tendsto (fun k => Y k ω) atTop (𝓝 (y ω))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-x ω)*y ω) ∂P) ≤
      ENNReal.ofReal (∫ ω, Real.exp (-x₀ ω)*y₀ ω ∂P) := by
  refine signed_product_lintegral_le_of_localized hstop ?_ hY (fun k => ?_)
  · intro k
    exact ((p k 0).product_integrable le_rfl).congr ((hends k 0).mono fun ω hw => by
      simp only [hw.2.2.1,hw.2.2.2])
  · rw [integral_stopped_signed_product_eq (hK k) (hD k) (hH k) (p k)
      (hδ k) (hδb k) (hlim k) (hosc k) (hends k)]

end SBM.SelectionStoppedSignedProduct
