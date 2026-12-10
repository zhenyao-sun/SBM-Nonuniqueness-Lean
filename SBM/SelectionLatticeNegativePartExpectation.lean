import SBM.SelectionLatticeNegativePartTest
import Mathlib.MeasureTheory.Integral.Prod

namespace SBM.SelectionLatticeNegativePart

open MeasureTheory Set Filter

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Expectation of the negative part at each site. -/
noncomputable def expectedNeg (P : Measure Ω) (d : ℤ → ℝ → Ω → ℝ) (i : ℤ) (t : ℝ) : ℝ :=
  ∫ ω, negPart (d i t ω) ∂P

private theorem negPart_nonneg (x : ℝ) : 0 ≤ negPart x := le_max_right _ _
private theorem negPart_le_abs (x : ℝ) : negPart x ≤ |x| := max_le (neg_le_abs _) (abs_nonneg _)
private theorem continuous_negPart : Continuous negPart := continuous_id.neg.max continuous_const

/-- The scalar expected Itô formula needs only this one test and its two
derivatives. The bracket density is encoded as the square of the local
Walsh coefficient, with the width normalization absorbed into that coefficient. -/
noncomputable def smoothTestRate (ε a : ℝ) (d q σ : ℤ → ℝ → Ω → ℝ)
    (i : ℤ) (s : ℝ) (ω : Ω) : ℝ :=
  smoothSlope ε (d i s ω) * (a * (d (i - 1) s ω + d (i + 1) s ω - 2 * d i s ω) + q i s ω) +
    smoothCurvature ε (d i s ω) * (σ i s ω) ^ 2 / 2

set_option maxHeartbeats 500000 in
/-- The exact scalar expected test identity and the diagonal Lipschitz
estimate imply comparison on the entire lattice and time horizon. -/
theorem ae_nonneg_of_smooth_test {T a L C : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (d q σ : ℤ → ℝ → Ω → ℝ) (v : ℤ → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hd : ∀ i, Measurable (Function.uncurry (d i)))
    (hm : ∀ i t, t ∈ Icc 0 T → Integrable (d i t) P ∧ (∫ ω, |d i t ω| ∂P) ≤ C)
    (hc : ∀ᵐ ω ∂P, ∀ i, ContinuousOn (fun t => d i t ω) (Icc 0 T))
    (hq : ∀ i s, s ∈ Icc 0 T → ∀ᵐ ω ∂P, 0 ≤ q i s ω)
    (hσ : ∀ i s, s ∈ Icc 0 T → ∀ᵐ ω ∂P, |σ i s ω| ≤ L * |d i s ω|)
    (hRate : ∀ ε > 0, ∀ i,
      (∀ s ∈ Icc 0 T, Integrable (smoothTestRate ε a d q σ i s) P) ∧
      IntegrableOn (fun s => ∫ ω, smoothTestRate ε a d q σ i s ω ∂P) (Ioc 0 T))
    (hTest : ∀ ε > 0, ∀ i t, t ∈ Icc 0 T →
      (∫ ω, smoothNeg ε (d i t ω) ∂P) = smoothNeg ε (v i) +
        ∫ s in Ioc 0 t, ∫ ω, smoothTestRate ε a d q σ i s ω ∂P) :
    ∀ᵐ ω ∂P, ∀ i t, t ∈ Icc 0 T → 0 ≤ d i t ω := by
  let g := expectedNeg P d
  have hneg (i : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun ω => negPart (d i t ω)) P := by
    have hM := (hd i).comp (measurable_const.prodMk measurable_id :
      Measurable (fun ω : Ω => (t, ω)))
    apply (hm i t ht).1.abs.mono' (continuous_negPart.measurable.comp hM).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      change ‖negPart (d i t ω)‖ ≤ |d i t ω|
      rw [Real.norm_eq_abs, abs_of_nonneg (negPart_nonneg _)]
      exact negPart_le_abs _
  have hg (i : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ g i t ∧ g i t ≤ C := by
    refine ⟨integral_nonneg (fun _ => negPart_nonneg _), ?_⟩
    exact (integral_mono (hneg i t ht) (hm i t ht).1.abs (fun _ => negPart_le_abs _)).trans
      (hm i t ht).2
  have hi (i : ℤ) : IntegrableOn (g i) (Ioc 0 T) := by
    have hmg : Measurable (g i) :=
      ((continuous_negPart.measurable.comp (hd i)).stronglyMeasurable.integral_prod_right'
        (ν := P)).measurable
    refine (integrable_const (μ := volume.restrict (Ioc 0 T)) C).mono' hmg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have H := hg i t (Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs, abs_of_nonneg H.1]
    exact H.2
  have hsmooth (ε : ℝ) (hε : 0 < ε) (i : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun ω => smoothNeg ε (d i t ω)) P := by
    have hM := (hd i).comp (measurable_const.prodMk measurable_id :
      Measurable (fun ω : Ω => (t, ω)))
    have hsm : Continuous (smoothNeg ε) := continuous_iff_continuousAt.mpr
      (fun x => (hasDerivAt_smoothNeg hε x).continuousAt)
    refine ((hneg i t ht).add (integrable_const (ε / 2))).mono'
      (hsm.measurable.comp hM).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      have H := smoothNeg_bounds hε.le (d i t ω)
      rw [Real.norm_eq_abs, abs_of_nonneg ((negPart_nonneg _).trans H.1)]
      exact H.2
  have hs (ε : ℝ) (hε : 0 < ε) (i : ℤ) (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ ω, smoothTestRate ε a d q σ i s ω ∂P) ≤
        a * (g (i - 1) s + g (i + 1) s) + (a + L ^ 2 / 4) * ε := by
    let B (ω : Ω) := a * (negPart (d (i - 1) s ω) + negPart (d (i + 1) s ω)) +
      (a + L ^ 2 / 4) * ε
    have hB : Integrable B P :=
      (((hneg (i - 1) s hs).add (hneg (i + 1) s hs)).const_mul a).add (integrable_const _)
    calc
      _ ≤ ∫ ω, B ω ∂P := by
        apply integral_mono_ae ((hRate ε hε i).1 s hs) hB
        filter_upwards [hq i s hs, hσ i s hs] with ω hq' hσ'
        have h1 := smoothSlope_drift_le hε ha hq' (d i s ω) (d (i - 1) s ω) (d (i + 1) s ω)
        have h2 := smoothCurvature_mul_sq_le hε hL hσ'
        dsimp only [smoothTestRate, B]
        nlinarith only [h1, h2]
      _ = _ := by
        let N (ω : Ω) := negPart (d (i - 1) s ω) + negPart (d (i + 1) s ω)
        have hN : Integrable N P := (hneg (i - 1) s hs).add (hneg (i + 1) s hs)
        have hSplit : (∫ ω, B ω ∂P) =
            (∫ ω, a * N ω ∂P) + ∫ _ : Ω, (a + L ^ 2 / 4) * ε ∂P :=
          integral_add (hN.const_mul a) (integrable_const _)
        have hSum : (∫ ω, N ω ∂P) = g (i - 1) s + g (i + 1) s :=
          integral_add (hneg (i - 1) s hs) (hneg (i + 1) s hs)
        rw [hSplit, integral_const_mul, hSum]
        simp only [integral_const, measureReal_univ_eq_one, one_smul]
  have hstep : ∀ ε > 0, ∀ i t, t ∈ Icc 0 T →
      g i t ≤ a * (∫ s in Ioc 0 t, g (i - 1) s + g (i + 1) s) +
        (1 / 2 + (a + L ^ 2 / 4) * T) * ε := by
    intro ε hε i t ht
    let K := a + L ^ 2 / 4
    let μ := volume.restrict (Ioc 0 t)
    have hG : Integrable (fun s => g (i - 1) s + g (i + 1) s) μ :=
      (hi (i - 1)).mono_set (Ioc_subset_Ioc_right ht.2) |>.add
        ((hi (i + 1)).mono_set (Ioc_subset_Ioc_right ht.2))
    have hM : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
    letI := hM
    have hs' : (∫ s in Ioc 0 t, ∫ ω, smoothTestRate ε a d q σ i s ω ∂P) ≤
        ∫ s in Ioc 0 t, a * (g (i - 1) s + g (i + 1) s) + K * ε := by
      apply integral_mono_ae ((hRate ε hε i).2.mono_set (Ioc_subset_Ioc_right ht.2))
        ((hG.const_mul a).add (integrable_const _))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
      exact hs ε hε i s ⟨hs'.1.le, hs'.2.trans ht.2⟩
    have hbase : smoothNeg ε (v i) ≤ ε / 2 := by
      simpa only [negPart, max_eq_right (neg_nonpos.mpr (hv i)), zero_add] using
        (smoothNeg_bounds hε.le (v i)).2
    have hmass : (∫ _ in Ioc 0 t, K * ε) = t * (K * ε) := by
      simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal ht.1]
    calc
      _ ≤ ∫ ω, smoothNeg ε (d i t ω) ∂P :=
        integral_mono (hneg i t ht) (hsmooth ε hε i t ht) (fun _ => (smoothNeg_bounds hε.le _).1)
      _ = _ := hTest ε hε i t ht
      _ ≤ ε / 2 + (∫ s in Ioc 0 t, a * (g (i - 1) s + g (i + 1) s) + K * ε) :=
        add_le_add hbase hs'
      _ = ε / 2 + (a * (∫ s in Ioc 0 t, g (i - 1) s + g (i + 1) s) + t * (K * ε)) := by
        have hSplit :
            (∫ s in Ioc 0 t, a * (g (i - 1) s + g (i + 1) s) + K * ε) =
            (∫ s in Ioc 0 t, a * (g (i - 1) s + g (i + 1) s)) + ∫ _ in Ioc 0 t, K * ε :=
          integral_add (hG.const_mul a) (integrable_const _)
        rw [hSplit, integral_const_mul, hmass]
      _ ≤ _ := by
        have hK : 0 ≤ K := by dsimp only [K]; positivity
        have h := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hK hε.le)
        dsimp only [K] at h ⊢
        nlinarith only [h]
  have hzero := eq_zero_of_neighbor_integral ha g hg hi (neighbor_integral_of_smoothing g hstep)
  have hn (i : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ ω ∂P, 0 ≤ d i t ω := by
    have H := (integral_eq_zero_iff_of_nonneg (fun _ => negPart_nonneg _) (hneg i t ht)).mp
      (hzero i t ht)
    filter_upwards [H] with ω hω
    have H' := le_max_left (-(d i t ω)) (0 : ℝ)
    change negPart (d i t ω) = 0 at hω
    change -(d i t ω) ≤ negPart (d i t ω) at H'
    linarith
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have hDae (i : ℤ) : ∀ᵐ ω ∂P, ∀ t ∈ D, 0 ≤ d i t ω :=
    (ae_ball_iff hDc).mpr (fun t _ => hn i t t.property)
  filter_upwards [hc, ae_all_iff.mpr hDae] with ω hω hω'
  intro i t ht
  have hcont : Continuous (fun r : Icc (0 : ℝ) T => d i r ω) :=
    continuousOn_iff_continuous_restrict.mp (hω i)
  have hclosed : IsClosed {r : Icc (0 : ℝ) T | 0 ≤ d i r ω} :=
    isClosed_le continuous_const hcont
  exact closure_minimal (hω' i) hclosed (hD (⟨t, ht⟩ : Icc (0 : ℝ) T))

end SBM.SelectionLatticeNegativePart
