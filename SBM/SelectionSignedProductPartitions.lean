import SBM.SelectionSignedProductTaylor
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Process.Filtration

open MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace SBM.SelectionSignedProductPartitions

open SBM.SelectionSignedProductTaylor

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω}

private theorem integral_mul_zero_of_condExp_zero {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    [SigmaFinite (P.trim hm)] {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hfg : Integrable (f*g) P) (hg : Integrable g P) (hz : P[g|m] =ᵐ[P] 0) :
    (∫ ω, f ω*g ω ∂P) = 0 := by
  calc
    _ = ∫ ω, (P[f*g|m]) ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (0 : ℝ) ∂P := by
      apply integral_congr_ae
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hf hfg hg, hz] with ω h₁ h₂
      simp only [h₁,Pi.mul_apply,h₂,Pi.zero_apply,mul_zero]
    _ = 0 := integral_zero _ _

omit m₀ in
private theorem bounded_exp_weight {m : MeasurableSpace Ω} {X Y : Ω → ℝ}
    (hX : Measurable[m] X) (hY : Measurable[m] Y) {K : ℝ}
    (hXK : ∀ ω, |X ω| ≤ K) (hYK : ∀ ω, |Y ω| ≤ K) :
    Measurable[m] (fun ω => Real.exp (-X ω)*Y ω) ∧
      ∀ ω, ‖Real.exp (-X ω)*Y ω‖ ≤ Real.exp K*K := by
  refine ⟨(Real.continuous_exp.measurable.comp hX.neg).mul hY, fun ω => ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr ((neg_le_abs _).trans (hXK ω))) (hYK ω)
    (abs_nonneg _) (Real.exp_pos _).le

/-- Past-event versions of the martingale and cross-isometry identities
suffice for the conditional centering used on a partition. -/
theorem condExp_zero_of_setIntegral_zero {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    [SigmaFinite (P.trim hm)] {g : Ω → ℝ} (hg : Integrable g P)
    (h : ∀ S, MeasurableSet[m] S → (∫ ω in S, g ω ∂P) = 0) :
    P[g|m] =ᵐ[P] 0 := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hg (fun _ _ _ => integrable_zero _ _ _)
    (fun S hS _ => ?_) stronglyMeasurable_zero.aestronglyMeasurable
  simpa using (h S hS).symm

/-- Exact centered increments of the two martingales and of the square and
cross compensate the full predictable term of one localized Taylor step. -/
theorem innovation_integral_zero {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    [SigmaFinite (P.trim hm)] {X Y M N A C : Ω → ℝ} {K : ℝ}
    (hX : Measurable[m] X) (hY : Measurable[m] Y)
    (hXK : ∀ ω, |X ω| ≤ K) (hYK : ∀ ω, |Y ω| ≤ K)
    (hiM : Integrable M P) (hiN : Integrable N P)
    (hiA : Integrable (fun ω => M ω^2-A ω) P)
    (hiC : Integrable (fun ω => M ω*N ω-C ω) P)
    (hM : P[M|m] =ᵐ[P] 0) (hN : P[N|m] =ᵐ[P] 0)
    (hA : P[(fun ω => M ω^2-A ω)|m] =ᵐ[P] 0)
    (hC : P[(fun ω => M ω*N ω-C ω)|m] =ᵐ[P] 0) :
    Integrable (fun ω => innovation (X ω) (Y ω) (M ω) (N ω) (A ω) (C ω)) P ∧
    (∫ ω, innovation (X ω) (Y ω) (M ω) (N ω) (A ω) (C ω) ∂P) = 0 := by
  let w (ω : Ω) := Real.exp (-X ω)
  let z (ω : Ω) := w ω * Y ω
  have hw : Measurable[m] w := Real.continuous_exp.measurable.comp hX.neg
  have hz := bounded_exp_weight hX hY hXK hYK
  have hwK (ω : Ω) : ‖w ω‖ ≤ Real.exp K := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hXK ω))
  have hi₁ := hiN.bdd_mul (hw.mono hm le_rfl).aestronglyMeasurable ⟨_, hwK⟩
  have hi₂ := hiM.bdd_mul (hz.1.mono hm le_rfl).aestronglyMeasurable ⟨_, hz.2⟩
  have hi₃ := hiA.bdd_mul (hz.1.mono hm le_rfl).aestronglyMeasurable ⟨_, hz.2⟩
  have hi₄ := hiC.bdd_mul (hw.mono hm le_rfl).aestronglyMeasurable ⟨_, hwK⟩
  have hwS : StronglyMeasurable[m] w := hw.stronglyMeasurable
  have hzS : StronglyMeasurable[m] z := hz.1.stronglyMeasurable
  have hz₁ := @integral_mul_zero_of_condExp_zero Ω m₀ P m hm _ w N hwS hi₁ hiN hN
  have hz₂ := @integral_mul_zero_of_condExp_zero Ω m₀ P m hm _ z M hzS hi₂ hiM hM
  have hz₃ := @integral_mul_zero_of_condExp_zero Ω m₀ P m hm _ z _ hzS hi₃ hiA hA
  have hz₄ := @integral_mul_zero_of_condExp_zero Ω m₀ P m hm _ w _ hwS hi₄ hiC hC
  have hEq (ω : Ω) : innovation (X ω) (Y ω) (M ω) (N ω) (A ω) (C ω) =
      w ω*N ω - z ω*M ω + (z ω*(M ω^2-A ω))/2 - w ω*(M ω*N ω-C ω) := by
    unfold innovation w z
    ring
  simp_rw [hEq]
  refine ⟨((hi₁.sub hi₂).add (hi₃.div_const 2)).sub hi₄, ?_⟩
  let f₁ : Ω → ℝ := fun ω => w ω*N ω
  let f₂ : Ω → ℝ := fun ω => z ω*M ω
  let f₃ : Ω → ℝ := fun ω => z ω*(M ω^2-A ω)
  let f₄ : Ω → ℝ := fun ω => w ω*(M ω*N ω-C ω)
  let f₃' : Ω → ℝ := fun ω => f₃ ω/2
  have hi₁' : Integrable f₁ P := hi₁
  have hi₂' : Integrable f₂ P := hi₂
  have hi₃' : Integrable f₃' P := hi₃.div_const 2
  have hi₄' : Integrable f₄ P := hi₄
  change (∫ ω, ((f₁-f₂+f₃')-f₄) ω ∂P) = 0
  rw [integral_sub' ((hi₁'.sub hi₂').add hi₃') hi₄', integral_add' (hi₁'.sub hi₂') hi₃',
    integral_sub' hi₁' hi₂']
  change (∫ ω, f₁ ω ∂P) - (∫ ω, f₂ ω ∂P) + (∫ ω, f₃ ω/2 ∂P) - (∫ ω, f₄ ω ∂P) = 0
  rw [integral_div]
  have a : (∫ ω, f₁ ω ∂P) = 0 := hz₁
  have b : (∫ ω, f₂ ω ∂P) = 0 := hz₂
  have c : (∫ ω, f₃ ω ∂P) = 0 := hz₃
  have d : (∫ ω, f₄ ω ∂P) = 0 := hz₄
  rw [a,b,c,d]
  norm_num

/-- Sum the signed-product approximation on a finite partition. The centered
innovation has zero mean and all errors enter through one integrable bound. -/
theorem abs_integral_product_partition_sub_le [IsFiniteMeasure P]
    {X Y : ℕ → Ω → ℝ} {I R : ℕ → Ω → ℝ} {l : ℕ} {K : ℝ}
    (hX : ∀ i ≤ l, Measurable (X i)) (hY : ∀ i ≤ l, Measurable (Y i))
    (hXK : ∀ i ≤ l, ∀ ω, |X i ω| ≤ K) (hYK : ∀ i ≤ l, ∀ ω, |Y i ω| ≤ K)
    (hI : ∀ i < l, Integrable (I i) P ∧ (∫ ω, I i ω ∂P) = 0)
    (hR : ∀ i < l, Integrable (R i) P)
    (herr : ∀ i < l, ∀ᵐ ω ∂P,
       |Real.exp (-X (i+1) ω)*Y (i+1) ω - Real.exp (-X i ω)*Y i ω - I i ω| ≤ R i ω) :
    |(∫ ω, Real.exp (-X l ω)*Y l ω ∂P) - ∫ ω, Real.exp (-X 0 ω)*Y 0 ω ∂P| ≤
      ∑ i ∈ range l, ∫ ω, R i ω ∂P := by
  let F (i : ℕ) (ω : Ω) := Real.exp (-X i ω)*Y i ω
  have hiF (i : ℕ) (hi : i ≤ l) : Integrable (F i) P := by
    have h := bounded_exp_weight (hX i hi) (hY i hi) (hXK i hi) (hYK i hi)
    exact (integrable_const (Real.exp K*K)).mono' h.1.aestronglyMeasurable
      (ae_of_all _ h.2)
  have hstep (i : ℕ) (hi : i < l) :
      |(∫ ω, F (i+1) ω ∂P) - ∫ ω, F i ω ∂P| ≤ ∫ ω, R i ω ∂P := by
    have hiD := (hiF (i+1) hi).sub (hiF i hi.le)
    have hEq : (∫ ω, F (i+1) ω ∂P) - (∫ ω, F i ω ∂P) =
        ∫ ω, F (i+1) ω-F i ω-I i ω ∂P := by
      change _ = ∫ ω, ((F (i+1)-F i)-I i) ω ∂P
      rw [integral_sub' hiD (hI i hi).1, integral_sub' (hiF (i+1) hi) (hiF i hi.le),
        (hI i hi).2,sub_zero]
    rw [hEq]
    exact abs_integral_le_integral_abs.trans
      (integral_mono_ae (hiD.sub (hI i hi).1).abs (hR i hi) (herr i hi))
  change |(∫ ω, F l ω ∂P) - ∫ ω, F 0 ω ∂P| ≤ _
  rw [← sum_range_sub (fun i => ∫ ω, F i ω ∂P) l]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i hi => hstep i (mem_range.mp hi))

/-- Quantitative signed-product estimate on a bounded stopped mesh.
The remainder is explicit even for random local oscillation bounds. -/
theorem abs_integral_signed_product_partition_le [IsFiniteMeasure P]
    (F : Filtration ℕ m₀) [SigmaFiniteFiltration P F]
    {X Y M N A C δ : ℕ → Ω → ℝ} {l : ℕ} {K : ℝ}
    (hX : ∀ i ≤ l, Measurable[F i] (X i)) (hY : ∀ i ≤ l, Measurable[F i] (Y i))
    (hXK : ∀ i ≤ l, ∀ ω, |X i ω| ≤ K) (hYK : ∀ i ≤ l, ∀ ω, |Y i ω| ≤ K)
    (hcomp : ∀ i < l, ∀ᵐ ω ∂P, X (i+1) ω-X i ω = M i ω+A i ω/2 ∧
      Y (i+1) ω-Y i ω = N i ω+C i ω)
    (hosc : ∀ i < l, ∀ᵐ ω ∂P, |X (i+1) ω-X i ω| ≤ δ i ω ∧
      |Y (i+1) ω-Y i ω| ≤ δ i ω ∧ |M i ω| ≤ δ i ω)
    (hI : ∀ i < l, Integrable (M i) P ∧ Integrable (N i) P ∧
      Integrable (fun ω => M i ω^2-A i ω) P ∧ Integrable (fun ω => M i ω*N i ω-C i ω) P)
    (hc : ∀ i < l, (P[M i|F i] =ᵐ[P] 0) ∧ (P[N i|F i] =ᵐ[P] 0) ∧
      (P[(fun ω => M i ω^2-A i ω)|F i] =ᵐ[P] 0) ∧
      (P[(fun ω => M i ω*N i ω-C i ω)|F i] =ᵐ[P] 0))
    (hR : ∀ i < l, Integrable (fun ω => Real.exp K * δ i ω *
      ((K*Real.exp (δ i ω)+1)*(X (i+1) ω-X i ω)^2+(K+1)*|A i ω|+|C i ω|)) P) :
    |(∫ ω, Real.exp (-X l ω)*Y l ω ∂P) - ∫ ω, Real.exp (-X 0 ω)*Y 0 ω ∂P| ≤
      ∑ i ∈ range l, ∫ ω, Real.exp K * δ i ω *
        ((K*Real.exp (δ i ω)+1)*(X (i+1) ω-X i ω)^2+(K+1)*|A i ω|+|C i ω|) ∂P := by
  refine abs_integral_product_partition_sub_le
    (fun i hi => (hX i hi).mono (F.le i) le_rfl)
    (fun i hi => (hY i hi).mono (F.le i) le_rfl) hXK hYK
    (I := fun i ω => innovation (X i ω) (Y i ω) (M i ω) (N i ω) (A i ω) (C i ω))
    ?_ hR ?_
  · intro i hi
    obtain ⟨hm, hn, ha, hc'⟩ := hI i hi
    obtain ⟨hcm, hcn, hca, hcc⟩ := hc i hi
    exact @innovation_integral_zero Ω m₀ P (F i) (F.le i) _ _ _ _ _ _ _ K
      (hX i hi.le) (hY i hi.le) (hXK i hi.le) (hYK i hi.le) hm hn ha hc' hcm hcn hca hcc
  · intro i hi
    filter_upwards [hcomp i hi, hosc i hi] with ω hD hδ
    have hx : X i ω + (X (i+1) ω-X i ω) = X (i+1) ω := by ring
    have hy : Y i ω + (Y (i+1) ω-Y i ω) = Y (i+1) ω := by ring
    have hb : |Y i ω + (Y (i+1) ω-Y i ω)| ≤ K := by rw [hy]; exact hYK (i+1) hi ω
    have h := abs_product_increment_sub_innovation_le hD.1 hD.2 (hXK i hi.le ω)
      (hYK i hi.le ω) hb hδ.1 hδ.2.1 hδ.2.2
    simpa only [hx,hy] using h

end SBM.SelectionSignedProductPartitions
