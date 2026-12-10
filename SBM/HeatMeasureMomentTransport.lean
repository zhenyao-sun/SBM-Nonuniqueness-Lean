import SBM.ConditionalNonnegativeLimit
import SBM.HeatPolynomialTransport
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace SBM

private theorem tendsto_clip_nat (a : ℝ) :
    Tendsto (fun n : ℕ => min (n : ℝ) a) atTop (𝓝 a) := by
  obtain ⟨n, hn⟩ := exists_nat_ge a
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun k hk => ?_⟩)
  exact (min_eq_right (hn.trans (by exact_mod_cast hk))).symm

/-- The finite conditional heat transport of bounded tests extends
to a measurable nonnegative spatial moment whenever its propagated
earlier moment is integrable. -/
theorem condExp_heat_measure_moment
    {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {ν μ : Ω → Measure ℝ} (hν : Measurable[m] ν) (hμ : Measurable[mΩ] μ)
    (hν₁ : ∀ ω, ν ω univ ≤ 1) (hμ₁ : ∀ ω, μ ω univ ≤ 1)
    {s : ℝ} (hs : 0 ≤ s)
    (hTest : ∀ (v : ℝ → ℝ), Measurable v → (∀ x, 0 ≤ v x) → (∃ B : ℝ, ∀ x, |v x| ≤ B) →
      Q[(fun ω => ∫ x, v x ∂μ ω) | m] =ᵐ[Q] fun ω => ∫ x, heatFlow v s x ∂ν ω)
    {v : ℝ → ℝ} (hv : Measurable v) (hv₀ : ∀ x, 0 ≤ v x)
    (hvi : ∀ x : ℝ, Integrable (fun z => v (x + z)) (gaussianReal 0 s.toNNReal))
    (hνi : ∀ᵐ ω ∂Q, Integrable (heatFlow v s) (ν ω))
    (hI : Integrable (fun ω => ∫ x, heatFlow v s x ∂ν ω) Q) :
    (∀ᵐ ω ∂Q, Integrable v (μ ω)) ∧ Integrable (fun ω => ∫ x, v x ∂μ ω) Q ∧
      Q[(fun ω => ∫ x, v x ∂μ ω) | m] =ᵐ[Q] fun ω => ∫ x, heatFlow v s x ∂ν ω := by
  letI : MeasurableSpace Ω := mΩ
  let vC (n : ℕ) (x : ℝ) := min (n : ℝ) (v x)
  let G := gaussianReal 0 s.toNNReal
  let X (n : ℕ) (ω : Ω) := ∫ x, vC n x ∂μ ω
  let Y (n : ℕ) (ω : Ω) := ∫ x, heatFlow (vC n) s x ∂ν ω
  let Xlim (ω : Ω) := ∫⁻ x, ENNReal.ofReal (v x) ∂μ ω
  let y (ω : Ω) := ∫ x, heatFlow v s x ∂ν ω
  have hvm (n : ℕ) : Measurable (vC n) := measurable_const.min hv
  have hvB (n : ℕ) (x : ℝ) : 0 ≤ vC n x ∧ vC n x ≤ n :=
    ⟨le_min (Nat.cast_nonneg _) (hv₀ x), min_le_left _ _⟩
  have hvMono (x : ℝ) : Monotone (fun n => vC n x) := fun _ _ hij =>
    min_le_min_right _ (Nat.cast_le.mpr hij)
  have hgm (f : ℝ → ℝ) (hf : Measurable f) : Measurable (heatFlow f s) :=
    (measurable_heatFlow_pair hf).comp (measurable_const.prodMk measurable_id)
  have hc₀ (n : ℕ) (x : ℝ) : 0 ≤ heatFlow (vC n) s x :=
    heatFlow_nonneg_of_nonneg (fun x => (hvB n x).1) s x
  have hcB (n : ℕ) (x : ℝ) : |heatFlow (vC n) s x| ≤ n :=
    abs_heatFlow_le (hvm n) (fun x => (abs_of_nonneg (hvB n x).1).trans_le (hvB n x).2) s x
  have hcI (n : ℕ) (x : ℝ) : Integrable (fun z => vC n (x + z)) G :=
    (integrable_const (n : ℝ)).mono' ((hvm n).comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_of_nonneg (hvB n _).1).trans_le (hvB n _).2)
  have hMono (x : ℝ) : Monotone (fun n => heatFlow (vC n) s x) := by
    intro i j hij
    change heatFlow (vC i) s x ≤ heatFlow (vC j) s x
    rw [heatFlow_eq_centeredGaussian _ (hvm i) hs, heatFlow_eq_centeredGaussian _ (hvm j) hs]
    exact integral_mono (hcI i x) (hcI j x) (fun z => hvMono (x + z) hij)
  have hLe (n : ℕ) (x : ℝ) : heatFlow (vC n) s x ≤ heatFlow v s x := by
    rw [heatFlow_eq_centeredGaussian _ (hvm n) hs, heatFlow_eq_centeredGaussian _ hv hs]
    exact integral_mono (hcI n x) (hvi x) (fun z => min_le_right _ _)
  have hClim (x : ℝ) : Tendsto (fun n => heatFlow (vC n) s x) atTop (𝓝 (heatFlow v s x)) := by
    simp_rw [heatFlow_eq_centeredGaussian _ (hvm _) hs, heatFlow_eq_centeredGaussian _ hv hs]
    exact tendsto_integral_of_dominated_convergence (fun z => v (x + z))
      (fun n => (hcI n x).aestronglyMeasurable) (hvi x)
      (fun n => ae_of_all _ fun z => (Real.norm_of_nonneg (hvB n _).1).trans_le (min_le_right _ _))
      (ae_of_all _ fun z => tendsto_clip_nat (v (x + z)))
  have hXm (n : ℕ) : Measurable (X n) := by
    have he (ω : Ω) : X n ω = (∫⁻ x, ENNReal.ofReal (vC n x) ∂μ ω).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (hvB n x).1) (hvm n).aestronglyMeasurable
    rw [funext he]
    exact ((Measure.measurable_lintegral (hvm n).ennreal_ofReal).comp hμ).ennreal_toReal
  have hYm {f : ℝ → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) :
      Measurable[m] (fun ω => ∫ x, f x ∂ν ω) := by
    have he (ω : Ω) : (∫ x, f x ∂ν ω) = (∫⁻ x, ENNReal.ofReal (f x) ∂ν ω).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hf.aestronglyMeasurable
    simp_rw [he]
    exact ((Measure.measurable_lintegral hf.ennreal_ofReal).comp hν).ennreal_toReal
  have hBnd {r : Measure ℝ} (hr : r univ ≤ 1) {f : ℝ → ℝ} (hf : Measurable f)
      {B : ℝ} (hB : 0 ≤ B) (hf₀ : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B) :
      Integrable f r ∧ 0 ≤ ∫ x, f x ∂r ∧ (∫ x, f x ∂r) ≤ B := by
    letI : IsFiniteMeasure r := ⟨hr.trans_lt ENNReal.one_lt_top⟩
    have hfi : Integrable f r := (integrable_const B).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (hf₀ x)).trans_le (hfB x))
    refine ⟨hfi, integral_nonneg hf₀, (integral_mono hfi (integrable_const B) hfB).trans ?_⟩
    rw [integral_const, smul_eq_mul]
    exact mul_le_of_le_one_left hB (by
      simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hr)
  have hXB (n : ℕ) (ω : Ω) :=
    hBnd (hμ₁ ω) (hvm n) (Nat.cast_nonneg _) (fun x => (hvB n x).1) (fun x => (hvB n x).2)
  have hYB (n : ℕ) (ω : Ω) :=
    hBnd (hν₁ ω) (hgm _ (hvm n)) (Nat.cast_nonneg _) (hc₀ n) (fun x => (le_abs_self _).trans (hcB n x))
  have hXi (n : ℕ) : Integrable (X n) Q :=
    (integrable_const (n : ℝ)).mono' (hXm n).aestronglyMeasurable (ae_of_all _ fun ω =>
      (Real.norm_of_nonneg (hXB n ω).2.1).trans_le (hXB n ω).2.2)
  have hYi (n : ℕ) : Integrable (Y n) Q :=
    (integrable_const (n : ℝ)).mono' ((hYm (hgm _ (hvm n)) (hc₀ n)).mono hm le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_of_nonneg (hYB n ω).2.1).trans_le (hYB n ω).2.2)
  have hEq (n : ℕ) : Q[X n | m] =ᵐ[Q] Y n :=
    hTest (vC n) (hvm n) (fun x => (hvB n x).1) ⟨n, fun x => (abs_of_nonneg (hvB n x).1).trans_le (hvB n x).2⟩
  have hX : ∀ᵐ ω ∂Q, 0 ≤ X 0 ω ∧ Monotone (fun n => X n ω) ∧
      Tendsto (fun n => ENNReal.ofReal (X n ω)) atTop (𝓝 (Xlim ω)) := ae_of_all _ fun ω => by
    refine ⟨(hXB 0 ω).2.1, fun i j hij => integral_mono (hXB i ω).1 (hXB j ω).1
      (fun x => hvMono x hij), ?_⟩
    have hXeq (n : ℕ) := ofReal_integral_eq_lintegral_ofReal (hXB n ω).1 (ae_of_all _ fun x => (hvB n x).1)
    simp_rw [X, hXeq]
    exact lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hvm n).ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun x _ _ hij => ENNReal.ofReal_le_ofReal (hvMono x hij))
      (ae_of_all _ fun x => (ENNReal.continuous_ofReal.tendsto (v x)).comp (tendsto_clip_nat (v x)))
  have hY : ∀ᵐ ω ∂Q, 0 ≤ Y 0 ω ∧ Monotone (fun n => Y n ω) ∧
      Tendsto (fun n => Y n ω) atTop (𝓝 (y ω)) := hνi.mono fun ω hi => by
    refine ⟨(hYB 0 ω).2.1, fun i j hij => integral_mono (hYB i ω).1 (hYB j ω).1
      (fun x => hMono x hij), ?_⟩
    exact tendsto_integral_of_dominated_convergence (heatFlow v s)
      (fun n => (hgm _ (hvm n)).aestronglyMeasurable) hi (fun n => ae_of_all _ fun x =>
        (Real.norm_of_nonneg (hc₀ n x)).trans_le (hLe n x)) (ae_of_all _ hClim)
  have hXmLim : Measurable Xlim := (Measure.measurable_lintegral hv.ennreal_ofReal).comp hμ
  have hym : StronglyMeasurable[m] y := (hYm (hgm _ hv) (heatFlow_nonneg_of_nonneg hv₀ s)).stronglyMeasurable
  obtain ⟨hfin, hInt, hCE⟩ := condExp_toReal_of_monotone_nonneg_limits hm hXi hYi hEq hX hY hXmLim.aemeasurable hym hI
  have hi : ∀ᵐ ω ∂Q, Integrable v (μ ω) := hfin.mono fun ω hω =>
    (lintegral_ofReal_ne_top_iff_integrable hv.aestronglyMeasurable (ae_of_all _ hv₀)).mp hω.ne
  have hConvert (ω : Ω) : (∫ x, v x ∂μ ω) = (Xlim ω).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hv₀) hv.aestronglyMeasurable
  exact ⟨hi, hInt.congr (ae_of_all _ fun ω => (hConvert ω).symm),
    (condExp_congr_ae (ae_of_all _ hConvert)).trans hCE⟩

end SBM
