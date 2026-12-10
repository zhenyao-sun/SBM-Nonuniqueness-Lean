import SBM.FrozenTiltedCrossMeanBound
import SBM.RegularizedFrozenBackwardHeat
import SBM.RegularizedReplayInitialMassL2
import SBM.WalshTerminalEnergy

open MeasureTheory ProbabilityTheory Set Filter

namespace SBM

open private ae_time_ne from SBM.RegularizedWeakMartingale

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 1600000 in
/-- Backward heat testing of the lower actual frozen replay under the
terminal gap likelihood costs at most half the elapsed time. -/
theorem RegularizedReplayState.frozen_tilted_heat_mean_le
    {η a r H T A : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (har : a ≤ r) (hrH : r ≤ H) (hrT : r ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f) {Bf : ℝ} (hBf : ∀ x, |f x| ≤ Bf)
    (U V : RegularizedReplayState W η (BoundedPredictableField.freeHeat f hf hBf))
    (hInitV : ∀ x, ∀ᵐ ω ∂P, V.field ω 0 x = f x)
    (hSupU : ∀ ω q y, 0 < q → (q, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → U.control ω q y = 0)
    (hSupV : ∀ ω q y, 0 < q → (q, y) ∉ Ioc 0 a ×ˢ Icc (-A) A → V.control ω q y = 0)
    (hPosU : ∀ ω q x, q ∈ Ioc 0 T → 0 ≤ U.field ω q x)
    (hPosV : ∀ ω q x, q ∈ Ioc 0 T → 0 ≤ V.field ω q x)
    (hOrd : ∀ q ∈ Icc a T, ∀ᵐ ω ∂P, ∀ x, V.field ω q x ≤ U.field ω q x)
    (k : PredictableL2 F)
    (hk : k.val = (timeCut Ω a)ᶜ.indicator ((timeCut Ω T).indicator (fun p =>
      regularizedCoeff η (U.field p.1 p.2.1 p.2.2) - regularizedCoeff η (V.field p.1 p.2.1 p.2.2))))
    {d : Ω → ℝ} (hd : StronglyMeasurable[F.filtration a] d) {B : ℝ} (hdB : ∀ ω, ‖d ω‖ ≤ B)
    {D : ℝ → Ω → ℝ} (hD : Martingale D F.filtration P)
    (hD₀ : ∀ ω, 0 ≤ D T ω) (hD₂ : MemLp (D T) 2 P) (hDa : D a =ᵐ[P] fun _ => 1)
    (hDnoise : ∀ q ∈ Icc a T, D q =ᵐ[P] fun ω => 1 + d ω * W.walshProcess k q ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    (hd₀ : ∀ ω ∈ E, 0 ≤ d ω)
    (hDgap : ∀ q ∈ Ioc a r, ∀ᵐ ω ∂P, ω ∈ E →
      D q ω = d ω * ∫ x, U.field ω q x - V.field ω q x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : Integrable φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1) :
    let Q := likelihoodMeasure P (D T)
    let Y (q : ℝ) (ω : Ω) := ∫ x, heatFlow φ (H - q) x * V.field ω q x
    Integrable (Y r) (Q[|E]) ∧
    (∫ ω, Y r ω ∂Q[|E]) ≤ (∫ ω, Y a ω ∂Q[|E]) + (r - a) / 2 := by
  intro Q Y
  have hDT : (∫ ω, D T ω ∂P) = 1 := by
    rw [← integral_condExp (F.filtration.le a), integral_congr_ae
      ((hD.condExp_ae_eq (har.trans hrT)).trans hDa)]
    simp
  letI : IsProbabilityMeasure Q :=
    likelihoodMeasure_isProbability (hD.integrable T) (ae_of_all _ hD₀) hDT
  have hE' : MeasurableSet E := F.filtration.le a E hE
  let ψ (q x : ℝ) := heatFlow φ (H - q) x
  let b := regularizedDriftSource η V.control V.field
  have hb := predictable_regularizedDriftSource η V.control V.field V.control_predictable V.field_predictable
  have hbI := (V.integrableSource_of_support hη hSupV).1
  have hFreeze (ω : Ω) (q x : ℝ) (hq : a < q) : b ω q x = 0 := by
    have hz := hSupV ω q x (ha.trans hq) (fun he => hq.not_ge he.1.2)
    simp [b, regularizedDriftSource, hz]
  have hφB (x : ℝ) : |φ x| ≤ 1 := (abs_of_nonneg (hφ₀ x)).trans_le (hφ₁ x)
  have hψm (q : ℝ) : Measurable (ψ q) :=
    (measurable_heatFlow_pair hφ.measurable).comp (measurable_const.prodMk measurable_id)
  have hψ₀ (q x : ℝ) : 0 ≤ ψ q x := heatFlow_nonneg_of_nonneg hφ₀ _ _
  have hψB (q x : ℝ) : |ψ q x| ≤ 1 := abs_heatFlow_le hφ.measurable hφB _ _
  obtain ⟨g, hg, hX⟩ := (V.prescribedMildOn (T := T) hf hBf hInitV).exists_frozen_backward_heat
    hη ha har hrH hrT hf hfI hb hbI hFreeze hφ hφI hφB
  have hXr : W.walshProcess g r =ᵐ[P] W.walshIntegral.integral g :=
    W.walshProcess_ae_eq_integral_of_support g r fun z hz => by
      rw [hg]
      dsimp only
      rw [if_neg (fun he : a ≤ z.2.1 ∧ z.2.1 < r => hz ⟨mem_univ _, ⟨ha.trans_le he.1, he.2.le⟩, mem_univ _⟩),
        zero_mul]
  have hga : (g.restrictTime a).val =ᵐ[noiseProductMeasure P] 0 := by
    have hne : ∀ᵐ z ∂noiseProductMeasure P, z.2.1 ≠ a :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun
        (measurable_fst.comp measurable_snd) (measurable_const : Measurable (fun _ : Ω × SpaceTime => a))).compl)).mpr
        (ae_of_all _ fun _ => ae_time_ne a)
    filter_upwards [hne] with z hz
    by_cases he : z ∈ timeCut Ω a
    · change (timeCut Ω a).indicator g.val z = _
      rw [indicator_of_mem he, hg]
      dsimp only
      rw [if_neg (fun h : a ≤ z.2.1 ∧ z.2.1 < r => hz (he.2.1.2.antisymm h.1)), zero_mul, Pi.zero_apply]
    · exact indicator_of_notMem he _
  have hS := W.frozen_tilted_test_setIntegral ha.le har hrT g k hd hdB hD hD₀ hD₂ hDnoise hga hE
  have hC := frozen_tilted_mixedCrossMean_le hη ha.le har hrT U.field V.field k g ψ
    (fun q _ x => ⟨hψ₀ q x, (le_abs_self _).trans (hψB q x)⟩) hk hg
    (fun q hq => (hOrd q ⟨hq.1.le, hq.2.trans hrT⟩).mono fun ω ho x =>
      ⟨hPosV ω q x ⟨ha.trans hq.1, hq.2.trans hrT⟩, ho x⟩)
    (fun q hq => ((U.integrable_spatial_field hη hf hfI hBf (ha.trans hq.1) hSupU
      (fun ω x => hPosU ω q x ⟨ha.trans hq.1, hq.2.trans hrT⟩)).prod_right_ae.and
      (V.integrable_spatial_field hη hf hfI hBf (ha.trans hq.1) hSupV
        (fun ω x => hPosV ω q x ⟨ha.trans hq.1, hq.2.trans hrT⟩)).prod_right_ae).mono
      (fun _ h => h.1.sub h.2))
    (hd.mono (F.filtration.le a)).measurable hdB hE hd₀ hD hDa hDgap
  have hYI (q : ℝ) (hq : q ∈ Icc a T) : Integrable (Y q) Q := by
    have hp (ω : Ω) (x : ℝ) : 0 ≤ V.field ω q x := hPosV ω q x ⟨ha.trans_le hq.1, hq.2⟩
    have hi := V.integrable_spatial_field hη hf hfI hBf (ha.trans_le hq.1) hSupV hp
    have hM := V.mass_memLp_two hη hf hfI hBf (ha.trans_le hq.1) hSupV
      (fun ω r x hr => hPosV ω r x ⟨hr.1, hr.2.trans hq.2⟩)
    have hm := (V.field_predictable.mono F.predictable_le le_rfl).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd) :
        Measurable (fun p : Ω × ℝ => (p.1, q, p.2)))
    have hYm : Measurable (Y q) :=
      (((hψm q).comp measurable_snd).mul hm).stronglyMeasurable.integral_prod_right'.measurable
    have hb : ∀ᵐ ω ∂P, ‖Y q ω‖ ≤ ‖∫ x, V.field ω q x‖ := hi.prod_right_ae.mono fun ω hω => by
      have hψi := hω.bdd_mul (hψm q).aestronglyMeasurable ⟨1, fun x => (Real.norm_eq_abs _).trans_le (hψB q x)⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun x => mul_nonneg (hψ₀ q x) (hp ω x)),
        Real.norm_of_nonneg (integral_nonneg (hp ω))]
      exact integral_mono hψi hω fun x =>
        mul_le_of_le_one_left (hp ω x) ((le_abs_self _).trans (hψB q x))
    have hz : MemLp (Y q) 2 P := hM.mono hYm.aestronglyMeasurable hb
    change Integrable (Y q) (P.withDensity (fun ω => ENNReal.ofReal (D T ω)))
    apply (integrable_withDensity_iff_integrable_smul'
      (((hD.adapted T).mono (F.filtration.le T)).measurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [ENNReal.toReal_ofReal (hD₀ _), smul_eq_mul] using hD₂.integrable_mul hz
  have he : ∀ᵐ ω ∂Q, Y r ω - Y a ω = W.walshProcess g r ω := by
    have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
    filter_upwards [hac.ae_le hX, hac.ae_le hXr] with ω he hω
    exact he.trans hω.symm
  have hProb : Q.real E = P.real E := by
    have ht := setIntegral_likelihoodMeasure F.filtration a ((hD.adapted T).mono (F.filtration.le T)).measurable
      (hD.integrable T) hD₀ (Z := fun _ => (1 : ℝ)) stronglyMeasurable_const
      (by simpa only [Pi.mul_def, mul_one] using hD.integrable T)
      (hD.condExp_ae_eq (har.trans hrT)).symm hE
    simpa only [setIntegral_const, smul_eq_mul, mul_one,
      integral_congr_ae (ae_restrict_of_ae hDa)] using ht
  have hDiff : (∫ ω in E, Y r ω ∂Q) - ∫ ω in E, Y a ω ∂Q ≤ (r - a) * (Q.real E / 2) := by
    rw [← integral_sub (hYI r ⟨har, hrT⟩).integrableOn (hYI a ⟨le_rfl, har.trans hrT⟩).integrableOn,
      integral_congr_ae (ae_restrict_of_ae he), hS, hProb]
    exact hC
  have hPQ : 0 < Q.real E := hProb.symm ▸ ENNReal.toReal_pos hEP (measure_ne_top P _)
  have hQR : Q E ≠ 0 := fun h => by
    have hz : Q.real E = 0 := by simp [measureReal_def, h]
    exact hPQ.ne' hz
  refine ⟨(hYI r ⟨har, hrT⟩).restrict.smul_measure (ENNReal.inv_ne_top.mpr hQR), ?_⟩
  simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← measureReal_def]
  have hx := mul_le_mul_of_nonneg_left hDiff (inv_nonneg.mpr hPQ.le)
  have hrhs : (Q.real E)⁻¹ * ((r - a) * (Q.real E / 2)) = (r - a) / 2 := by
    field_simp [hPQ.ne']
  rw [mul_sub, hrhs] at hx
  exact sub_le_iff_le_add.mp hx |>.trans_eq (add_comm _ _)

end SBM
