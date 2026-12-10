import SBM.SelectionLimit
import SBM.HeatFlowInitialDerivative
import SBM.SelectionTerminalScreenLocalization

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace SBM.SelectionTerminalScreenLimit

open SBM SBM.SelectionLimit SBM.SelectionInitialLocalization
open SBM.SelectionPhysicalScreenPerturbation SBM.SelectionScreenFreeRestart SBM.SelectionScreenedVariance
open SBM.SelectionTerminalScreenLocalization SBM.SelectionScreenInitialEnvelope

local instance : IsProbabilityMeasure pointSourceStandardGaussian :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1))

private theorem integrable_tempered_gaussian {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-b*(y-c)^2) * Real.exp |y|) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b/4)).const_mul
    (Real.exp (b*c^2+1/b))).mono'
    (by fun_prop) (ae_of_all _ fun y => ?_)
  have h₁ : y^2/2-c^2 ≤ (y-c)^2 := by nlinarith [sq_nonneg (y-2*c)]
  have h₂ : |y| ≤ (b/4)*y^2+1/b := by
    have he := mul_nonneg (by positivity : 0 ≤ b/4) (sq_nonneg (|y|-2/b))
    have hh : (b/4)*(|y|-2/b)^2 = (b/4)*y^2-|y|+1/b := by
      rw [sub_sq,sq_abs]; field_simp; ring
    rw [hh] at he
    linarith only [he]
  rw [Real.norm_of_nonneg (by positivity),← Real.exp_add,mul_comm,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h₁ hb.le]

private theorem heatFlow_tendsto_of_bounded_continuous {G : ℝ → ℝ} (hG : Continuous G)
    {B : ℝ} (hB : ∀ y, |G y| ≤ B) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun n => heatFlow G (ε n) y) atTop (𝓝 (G y)) := by
  simp_rw [fun n : ℕ => heatFlow_eq_standardGaussian G (hε n) y]
  rw [← show (∫ _ : ℝ, G y ∂pointSourceStandardGaussian) = G y by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun n => (hG.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hB _)
    (integrable_const B) (ae_of_all _ fun z => ?_)
  have hh : Tendsto (fun n => Real.sqrt (ε n)*z+y) atTop (𝓝 y) := by
    have hh' := Real.continuous_sqrt.continuousAt.tendsto.comp he
    simpa only [Real.sqrt_zero,zero_mul,zero_add] using (hh'.mul_const z).add_const y
  exact hG.continuousAt.tendsto.comp hh

private theorem abs_le_gaussian_constant {b B c : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    {G : ℝ → ℝ} (hG₀ : ∀ y, 0 ≤ G y)
    (hGb : ∀ y, G y ≤ B*Real.exp (-b*(y-c)^2)) (z : ℝ) : |G z| ≤ B := by
  rw [abs_of_nonneg (hG₀ z)]
  exact (hGb z).trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _))))

private theorem heatFlow_le_gaussian {G : ℝ → ℝ} (hG : Measurable G)
    {b b' B c : ℝ} (hb : 0 < b) (hb' : 0 < b') (hCmp : b'*(1+2*b) ≤ b)
    (hB : 0 ≤ B) (hG₀ : ∀ y, 0 ≤ G y)
    (hGb : ∀ y, G y ≤ B*Real.exp (-b*(y-c)^2)) {s : ℝ} (hs : s ≤ 1) (y : ℝ) :
    heatFlow G s y ≤ B * Real.exp (-b'*(y-c)^2) := by
  let g (z : ℝ) := Real.exp (-b*(z-c)^2)
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hgb (z : ℝ) : |B*g z| ≤ B := by
    rw [abs_of_nonneg (by dsimp [g]; positivity)]
    exact mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _)))
  refine (heatFlow_mono_bounded hG (hg.const_mul B) (abs_le_gaussian_constant hb hB hG₀ hGb) hgb hGb s y).trans ?_
  rw [heatFlow_const_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa [g] using heatFlow_gaussian_screen_le hb hb'.le hCmp zero_lt_one hs) hB

/-- The actual screen pairing is integrable at every sufficiently short positive time. -/
theorem physical_screen_pairing_integrable_short
    {q c a ζ tilt A b B s : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 ≤ tilt) (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 ≤ B)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Measurable G) (hG₀ : ∀ y, 0 ≤ G y)
    (hGb : ∀ y, G y ≤ B*Real.exp (-b*(y-c)^2))
    (hs : 0 < s) (hs₁ : s ≤ 1) (hSmall : A*tilt*a⁻¹*s ≤ 1) (w : WeightedProfile) :
    Integrable (fun y => H (s,y)*fieldValue w y) := by
  let b' := b/(1+2*b)
  have hb' : 0 < b' := by dsimp [b']; positivity
  have hCmp : b'*(1+2*b) ≤ b := by
    dsimp [b']; rw [div_mul_cancel₀ _ (by positivity)]
  let C := 2*tilt*B*‖w‖
  refine ((integrable_tempered_gaussian hb' c).const_mul C).mono'
    (((hH.measurable.comp ((measurable_const (a := s)).prodMk measurable_id)).mul
      (continuous_fieldValue.comp (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hH.nonneg _ _) (fieldValue_nonneg _ _))]
  have hp := physical_screen_le_free_short hq ha hζ htilt hA hV hH hG hG₀
    (abs_le_gaussian_constant hb hB hG₀ hGb) hSmall hs le_rfl y
  have hh := hp.trans (mul_le_mul_of_nonneg_left
    (heatFlow_le_gaussian hG hb hb' hCmp hB hG₀ hGb hs₁ y) (by positivity : 0 ≤ 2*tilt))
  exact (mul_le_mul hh (fieldValue_le w y) (fieldValue_nonneg _ _) (by positivity)).trans_eq
    (by dsimp [C]; ring)

/-- Pairing with the actual signed-screen perturbation converges in the moving tempered profile.
A Gaussian upper bound on its initial test suffices. -/
theorem physical_screen_pairing_tendsto {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (L : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A b B : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hb : 0 < b) (hB : 0 ≤ B)
    {V H : ℝ × ℝ → ℝ} {G : ℝ → ℝ}
    (hV : IsPointSourceLimit q c V) (hH : IsPhysicalScreenPerturbation V H G a ζ c tilt A)
    (hG : Continuous G) (hG₀ : ∀ y, 0 ≤ G y)
    (hGb : ∀ y, G y ≤ B * Real.exp (-b*(y-c)^2))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    {W : ℕ → WeightedProfile} {w : WeightedProfile} (hW : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => ∫ y, H (ε n,y)*fieldValue (W n) y) atTop
      (𝓝 (∫ y, (tilt*G y)*fieldValue w y)) := by
  let b' := b/(1+2*b)
  have hb' : 0 < b' := by dsimp [b']; positivity
  have hCmp : b'*(1+2*b) ≤ b := by
    dsimp [b']; rw [div_mul_cancel₀ _ (by positivity)]
  have hGw := abs_le_gaussian_constant hb hB hG₀ hGb
  have hFree (s : ℝ) := heatFlow_le_gaussian hG.measurable hb hb' hCmp hB hG₀ hGb (s := s)
  let M := A*tilt*a⁻¹
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hShort : ∀ᶠ n in atTop, ε n ≤ 1 ∧ M*ε n ≤ 1 := by
    have hm : Tendsto (fun n => M*ε n) atTop (𝓝 0) := by simpa using he.const_mul M
    exact (he.eventually_lt_const zero_lt_one).mp
      ((hm.eventually_lt_const zero_lt_one).mono fun _ hm' h₁ => ⟨h₁.le,hm'.le⟩)
  have hNorm : ∀ᶠ n in atTop, ‖W n‖ < ‖w‖+1 :=
    (continuous_norm.continuousAt.tendsto.comp hW).eventually_lt_const
      (lt_add_of_pos_right _ zero_lt_one)
  let C := 2*tilt*B*(‖w‖+1)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => C*(Real.exp (-b'*(y-c)^2)*Real.exp |y|))
    (Eventually.of_forall fun n => ((hH.measurable.comp
      (measurable_const.prodMk measurable_id)).mul (continuous_fieldValue.comp
      (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable)
    ?_ ((integrable_tempered_gaussian hb' c).const_mul C) (ae_of_all _ fun y => ?_)
  · filter_upwards [hShort,hNorm] with n hn hn'
    exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (hH.nonneg _ _) (fieldValue_nonneg _ _))]
      have hp := physical_screen_le_free_short hq ha hζ htilt.le hA hV hH
        hG.measurable hG₀ hGw hn.2 (hε n) le_rfl y
      have hh := hp.trans (mul_le_mul_of_nonneg_left (hFree _ hn.1 y) (by positivity : 0 ≤ 2*tilt))
      have hval := (fieldValue_le (W n) y).trans
        (mul_le_mul_of_nonneg_left hn'.le (by positivity))
      exact (mul_le_mul hh hval (fieldValue_nonneg _ _) (by positivity)).trans_eq (by dsimp [C]; ring)
  · have hf := (heatFlow_tendsto_of_bounded_continuous hG hGw hε he y).const_mul tilt
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp he
    have hz : Tendsto (fun n => (M^2/2)*ε n+2*(q*kernelConstant*M)*Real.sqrt (ε n))
        atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using (he.const_mul (M^2/2)).add
        (hs.const_mul (2*(q*kernelConstant*M)))
    have hHlim : Tendsto (fun n => H (ε n,y)) atTop (𝓝 (tilt*G y)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [sub_zero] using hf.sub hz) (by simpa only [add_zero] using hf.add hz)
        (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      · have h := physical_screen_initial_heat_error L hq ha hζ htilt hA hV hH hG.measurable (hε n) y
        change |H (ε n,y)-heatFlow (fun z => tilt*G z) (ε n) y| ≤
          (M^2/2)*ε n+2*(q*kernelConstant*M)*Real.sqrt (ε n) at h
        rw [heatFlow_const_mul,abs_le] at h
        linarith only [h.1]
      · have h := physical_screen_initial_heat_error L hq ha hζ htilt hA hV hH hG.measurable (hε n) y
        change |H (ε n,y)-heatFlow (fun z => tilt*G z) (ε n) y| ≤
          (M^2/2)*ε n+2*(q*kernelConstant*M)*Real.sqrt (ε n) at h
        rw [heatFlow_const_mul,abs_le] at h
        linarith only [h.2]
    have hp : Tendsto (fun n => (W n,y)) atTop (𝓝 (w,y)) :=
      hW.prodMk_nhds tendsto_const_nhds
    have hv : Tendsto (fun p : WeightedProfile × ℝ => fieldValue p.1 p.2)
        (𝓝 (w,y)) (𝓝 (fieldValue w y)) := continuous_fieldValue.continuousAt
    have hv' := hv.comp hp
    exact hHlim.mul hv'

open SBM.SelectionPacking

private theorem gaussianTest_le_unit_gaussian {b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (ha₁ : a ≤ 1) (c y : ℝ) :
    gaussianTest b a c y ≤ a⁻¹ * Real.exp (-b*(y-c)^2) := by
  unfold gaussianTest
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (inv_nonneg.mpr ha.le)
  exact (div_le_iff₀ ha).mpr (by
    have h := mul_le_mul_of_nonpos_left ha₁ (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg (y-c)))
    simpa only [mul_one] using h)

private theorem continuous_gaussianTest (b a c : ℝ) : Continuous (gaussianTest b a c) := by
  unfold gaussianTest
  fun_prop

/-- The single screen is continuous, nonnegative and dominated by a unit-scale Gaussian. -/
theorem gaussian_screen_terminal_envelope {b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (ha₁ : a ≤ 1) (c : ℝ) :
    Continuous (gaussianTest b a c) ∧ (∀ y, 0 ≤ gaussianTest b a c y) ∧
      ∀ y, gaussianTest b a c y ≤ a⁻¹ * Real.exp (-b*(y-c)^2) :=
  ⟨continuous_gaussianTest b a c, fun y => by unfold gaussianTest; positivity,
    gaussianTest_le_unit_gaussian hb ha ha₁ c⟩

private theorem screenRadius_pos (j : ℕ) : 0 < dyadicRadius j :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- The full dyadic prefix has the same Gaussian envelope with the finite sum of scale factors. -/
theorem prefix_screen_terminal_envelope {b : ℝ} (hb : 0 < b) (k : ℕ) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ Continuous (prefixTest b k c) ∧ (∀ y, 0 ≤ prefixTest b k c y) ∧
      ∀ y, prefixTest b k c y ≤ C * Real.exp (-b*(y-c)^2) := by
  refine ⟨∑ j ∈ Finset.range (k+1), (dyadicRadius j)⁻¹,
    Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (screenRadius_pos j).le), ?_, ?_, ?_⟩
  · exact continuous_finset_sum _ fun j _ => continuous_gaussianTest b (dyadicRadius j) c
  · intro y
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (inv_nonneg.mpr (screenRadius_pos j).le) (Real.exp_pos _).le
  · intro y
    rw [prefixTest,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => gaussianTest_le_unit_gaussian hb (screenRadius_pos j) ?_ c y
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _))

/-- Exact single-screen terminal pairing. -/
theorem physical_gaussian_screen_pairing_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (L : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A b : ℝ} (hq : 0 < q) (ha : 0 < a) (ha₁ : a ≤ 1) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hb : 0 < b) {V H : ℝ × ℝ → ℝ}
    (hV : IsPointSourceLimit q c V)
    (hH : IsPhysicalScreenPerturbation V H (gaussianTest b a c) a ζ c tilt A)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    {W : ℕ → WeightedProfile} {w : WeightedProfile} (hW : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => ∫ y, H (ε n,y)*fieldValue (W n) y) atTop
      (𝓝 (∫ y, (tilt*gaussianTest b a c y)*fieldValue w y)) := by
  obtain ⟨hG, hG₀, hGb⟩ := gaussian_screen_terminal_envelope hb ha ha₁ c
  exact physical_screen_pairing_tendsto L hq ha hζ htilt hA hb (inv_nonneg.mpr ha.le)
    hV hH hG hG₀ hGb hε he hW

/-- Exact finite dyadic-prefix terminal pairing. -/
theorem physical_prefix_screen_pairing_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (L : PhysicalBridgeDrivingLaw ν)
    {q c a ζ tilt A b : ℝ} (hq : 0 < q) (ha : 0 < a) (hζ : 0 ≤ ζ)
    (htilt : 0 < tilt) (hA : 0 ≤ A) (hb : 0 < b) (k : ℕ) {V H : ℝ × ℝ → ℝ}
    (hV : IsPointSourceLimit q c V)
    (hH : IsPhysicalScreenPerturbation V H (prefixTest b k c) a ζ c tilt A)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    {W : ℕ → WeightedProfile} {w : WeightedProfile} (hW : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => ∫ y, H (ε n,y)*fieldValue (W n) y) atTop
      (𝓝 (∫ y, (tilt*prefixTest b k c y)*fieldValue w y)) := by
  obtain ⟨C, hC, hG, hG₀, hGb⟩ := prefix_screen_terminal_envelope hb k c
  exact physical_screen_pairing_tendsto L hq ha hζ htilt hA hb hC hV hH hG hG₀ hGb hε he hW

end SBM.SelectionTerminalScreenLimit
