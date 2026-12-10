import SBM.RegularizedForcedBackwardHeat
import SBM.FrozenWalshCombination

open Filter Function MeasureTheory Set

namespace SBM

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2250000 in
/-- A backward heat test of the four-field comparison error is
driven by the two signed coefficient gaps on the same noise. -/
theorem PrescribedRegularizedMildOn.exists_response_backward_heat_process
    {η a H T : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (haH : a ≤ H) (hHT : H ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c d e u v w y : Field Ω}
    (U : PrescribedRegularizedMildOn W η T f b u) (V : PrescribedRegularizedMildOn W η T f c v)
    (X : PrescribedRegularizedMildOn W η T f d w) (Y : PrescribedRegularizedMildOn W η T f e y)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hd : Measurable[F.predictable] (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2))
    (he : Measurable[F.predictable] (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2))
    (hbi : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hci : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    (hdi : Integrable (fun z : Ω × SpaceTime => d z.1 z.2.1 z.2.2) (P.prod intensity))
    (hei : Integrable (fun z : Ω × SpaceTime => e z.1 z.2.1 z.2.2) (P.prod intensity))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ) {B : ℝ} (hB : ∀ x, |φ x| ≤ B) :
    let ψ (s x : ℝ) := heatFlow φ (H - s) x
    let D (ω : Ω) (s x : ℝ) := (u ω s x - v ω s x) + (w ω s x - y ω s x)
    let S (ω : Ω) (s x : ℝ) := (b ω s x - c ω s x) + (d ω s x - e ω s x)
    let σ (ω : Ω) (s x : ℝ) :=
      (regularizedCoeff η (u ω s x) - regularizedCoeff η (v ω s x)) +
      (regularizedCoeff η (w ω s x) - regularizedCoeff η (y ω s x))
    let J (s : ℝ) (ω : Ω) := ∫ x, ψ s x * D ω s x
    let R (ω : Ω) (s : ℝ) := ∫ x, ψ s x * S ω s x
    ∃ g : PredictableL2 F,
      (∀ p, g.val p = if a ≤ p.2.1 ∧ p.2.1 < H then ψ p.2.1 p.2.2 * σ p.1 p.2.1 p.2.2 else 0) ∧
      (∀ᵐ ω ∂P, IntervalIntegrable (R ω) volume a H) ∧
      ∀ t ∈ Icc a H, ∀ᵐ ω ∂P, J t ω = J a ω + W.walshProcess g t ω + ∫ r in a..t, R ω r := by
  intro ψ D S σ J R
  obtain ⟨kU, hU, hUi, hUeq⟩ :=
    U.exists_forced_backward_heat_process hη ha haH hHT hf hfI hb hbi hφ hφI hB
  obtain ⟨kV, hV, hVi, hVeq⟩ :=
    V.exists_forced_backward_heat_process hη ha haH hHT hf hfI hc hci hφ hφI hB
  obtain ⟨kX, hX, hXi, hXeq⟩ :=
    X.exists_forced_backward_heat_process hη ha haH hHT hf hfI hd hdi hφ hφI hB
  obtain ⟨kY, hY, hYi, hYeq⟩ :=
    Y.exists_forced_backward_heat_process hη ha haH hHT hf hfI he hei hφ hφI hB
  let kUV := kU.addScaled kV (-1)
  let kXY := kX.addScaled kY (-1)
  let g := kUV.addScaled kXY 1
  have hg (p : Ω × SpaceTime) : g.val p =
      if a ≤ p.2.1 ∧ p.2.1 < H then ψ p.2.1 p.2.2 * σ p.1 p.2.1 p.2.2 else 0 := by
    change kU.val p + (-1) * kV.val p + 1 * (kX.val p + (-1) * kY.val p) = _
    rw [hU, hV, hX, hY]
    by_cases hp : a ≤ p.2.1 ∧ p.2.1 < H
    · simp only [if_pos hp, one_mul]
      change ψ p.2.1 p.2.2 * regularizedCoeff η (u p.1 p.2.1 p.2.2) +
        (-1) * (ψ p.2.1 p.2.2 * regularizedCoeff η (v p.1 p.2.1 p.2.2)) +
        (ψ p.2.1 p.2.2 * regularizedCoeff η (w p.1 p.2.1 p.2.2) +
        (-1) * (ψ p.2.1 p.2.2 * regularizedCoeff η (y p.1 p.2.1 p.2.2))) = _
      dsimp only [σ]
      ring
    · simp [hp]
  have hψ (s : ℝ) : Measurable (ψ s) :=
    (measurable_heatFlow_pair hφ.measurable).comp (measurable_const.prodMk measurable_id)
  have hψI (s : ℝ) : Integrable (ψ s) := integrable_heatFlow_L1 hφI _
  have hψB (s x : ℝ) : |ψ s x| ≤ B := abs_heatFlow_le hφ.measurable hB _ _
  have hSplit {A₁ A₂ A₃ A₄ : ℝ → ℝ} {θ : ℝ → ℝ}
      (h₁ : Integrable (fun x => θ x * A₁ x)) (h₂ : Integrable (fun x => θ x * A₂ x))
      (h₃ : Integrable (fun x => θ x * A₃ x)) (h₄ : Integrable (fun x => θ x * A₄ x)) :
      (∫ x, θ x * ((A₁ x - A₂ x) + (A₃ x - A₄ x))) =
        ((∫ x, θ x * A₁ x) - ∫ x, θ x * A₂ x) + ((∫ x, θ x * A₃ x) - ∫ x, θ x * A₄ x) := by
    have he : (fun x => θ x * ((A₁ x - A₂ x) + (A₃ x - A₄ x))) =
        ((fun x => θ x * A₁ x) - (fun x => θ x * A₂ x)) +
          ((fun x => θ x * A₃ x) - (fun x => θ x * A₄ x)) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [he]
    exact (integral_add (h₁.sub h₂) (h₃.sub h₄)).trans
      (congrArg₂ (· + ·) (integral_sub h₁ h₂) (integral_sub h₃ h₄))
  have hJ (t : ℝ) (ht : t ∈ Icc a H) : ∀ᵐ ω ∂P, J t ω =
      ((∫ x, ψ t x * u ω t x) - ∫ x, ψ t x * v ω t x) +
        ((∫ x, ψ t x * w ω t x) - ∫ x, ψ t x * y ω t x) := by
    have hT : t ∈ Icc 0 T := ⟨ha.le.trans ht.1, ht.2.trans hHT⟩
    filter_upwards [(U.test_integrable hT (hψ t) (hψI t)).1, (V.test_integrable hT (hψ t) (hψI t)).1,
      (X.test_integrable hT (hψ t) (hψI t)).1, (Y.test_integrable hT (hψ t) (hψI t)).1]
      with ω hu hv hw hy
    exact hSplit hu hv hw hy
  have hR : ∀ᵐ ω ∂P,
      (R ω) =ᵐ[volume.restrict (Ioc a H)] fun s =>
        ((∫ x, ψ s x * b ω s x) - ∫ x, ψ s x * c ω s x) +
          ((∫ x, ψ s x * d ω s x) - ∫ x, ψ s x * e ω s x) := by
    filter_upwards [hbi.prod_right_ae, hci.prod_right_ae, hdi.prod_right_ae, hei.prod_right_ae]
      with ω hbi hci hdi hei
    have hSec {B' : Field Ω} (hB' : Integrable (fun p : SpaceTime => B' ω p.1 p.2) intensity) :
        ∀ᵐ s ∂volume.restrict (Ioc a H), Integrable (fun x => ψ s x * B' ω s x) := by
      have he := hB'.integrableOn (s := Ioc a H ×ˢ (univ : Set ℝ))
      have hμ : intensity.restrict (Ioc a H ×ˢ (univ : Set ℝ)) =
          (volume.restrict (Ioc a H)).prod volume := by
        rw [intensity_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
          Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr]
        exact fun _ ht => ha.le.trans_lt ht.1
      rw [IntegrableOn, hμ] at he
      filter_upwards [he.prod_right_ae] with s hs
      exact hs.bdd_mul (hψ s).aestronglyMeasurable
        ⟨B, fun x => (Real.norm_eq_abs _).trans_le (hψB s x)⟩
    filter_upwards [hSec hbi, hSec hci, hSec hdi, hSec hei] with s hu hv hw hy
    exact hSplit hu hv hw hy
  have hRi : ∀ᵐ ω ∂P, IntervalIntegrable (R ω) volume a H := by
    filter_upwards [hUi, hVi, hXi, hYi, hR] with ω hu hv hw hy hω
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le haH).2
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le haH).1 ((hu.sub hv).add (hw.sub hy))).congr hω.symm
  refine ⟨g, hg, hRi, ?_⟩
  intro t ht
  filter_upwards [hJ t ht, hJ a ⟨le_rfl, haH⟩, hUeq t ht, hVeq t ht, hXeq t ht, hYeq t ht,
    W.walshProcess_add_scaled kU kV (-1) t, W.walshProcess_add_scaled kX kY (-1) t,
    W.walshProcess_add_scaled kUV kXY 1 t, hUi, hVi, hXi, hYi, hR]
    with ω hj hja hu hv hx hy hWal₁ hWal₂ hWal₃ hiu hiv hix hiy hr
  have hRtime : (∫ s in a..t, R ω s) =
      ((∫ s in a..t, ∫ x, ψ s x * b ω s x) - ∫ s in a..t, ∫ x, ψ s x * c ω s x) +
      ((∫ s in a..t, ∫ x, ψ s x * d ω s x) - ∫ s in a..t, ∫ x, ψ s x * e ω s x) := by
    have hsub : uIcc a t ⊆ uIcc a H := by
      rw [uIcc_of_le ht.1, uIcc_of_le haH]
      exact Icc_subset_Icc_right ht.2
    have hDom : volume.restrict (Ioc a t) ≤ volume.restrict (Ioc a H) :=
      Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
    calc
      _ = ∫ s in a..t, ((∫ x, ψ s x * b ω s x) - ∫ x, ψ s x * c ω s x) +
          ((∫ x, ψ s x * d ω s x) - ∫ x, ψ s x * e ω s x) := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        exact integral_congr_ae (ae_mono hDom hr)
      _ = _ := by
        have hu' := hiu.mono_set hsub
        have hv' := hiv.mono_set hsub
        have hx' := hix.mono_set hsub
        have hy' := hiy.mono_set hsub
        rw [intervalIntegral.integral_add (hu'.sub hv') (hx'.sub hy'),
          intervalIntegral.integral_sub hu' hv', intervalIntegral.integral_sub hx' hy']
  change W.walshProcess g t ω = _ at hWal₃
  change W.walshProcess kUV t ω = _ at hWal₁
  change W.walshProcess kXY t ω = _ at hWal₂
  rw [hj, hja, hWal₃, hWal₁, hWal₂, hRtime]
  linarith only [hu, hv, hx, hy]

end SBM
