import SBM.SelectedInitialMassWalsh
import SBM.RegularizedResponseMassProcess
import SBM.RegularizedReplayResponseWeak

open Filter MeasureTheory ProbabilityTheory Set

namespace SBM

open private regularizedCoeff_ordered_gap from SBM.RegularizedReplayResponseWeak

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}

set_option maxHeartbeats 2600000 in
/-- The ordered prescribed plus and minus responses have the archived
first and second selected gap moments once their signed source mean
and variation cap are supplied. The bracket uses the original shared
white noise and the actual two regularized coefficients. -/
theorem PrescribedRegularizedMildOn.selected_initial_gap_mass_moments
    {η a m : ℝ} (hη : 0 ≤ η) (ha : 0 < a) (hm : 0 < m)
    {f : ℝ → ℝ} (hf : Measurable f) (hfI : Integrable f)
    {b c u v : Field Ω}
    (U : PrescribedRegularizedMildOn W η (a + m) f b u)
    (V : PrescribedRegularizedMildOn W η (a + m) f c v)
    (hb : Measurable[F.predictable] (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2))
    (hc : Measurable[F.predictable] (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2))
    (hbi : Integrable (fun z : Ω × SpaceTime => b z.1 z.2.1 z.2.2) (P.prod intensity))
    (hci : Integrable (fun z : Ω × SpaceTime => c z.1 z.2.1 z.2.2) (P.prod intensity))
    (hPosU : ∀ t ∈ Ioc 0 (a + m), ∀ x, ∀ᵐ ω ∂P, 0 ≤ u ω t x)
    (hPosV : ∀ t ∈ Ioc 0 (a + m), ∀ x, ∀ᵐ ω ∂P, 0 ≤ v ω t x)
    (hOrd : ∀ r ∈ Icc a (a + m), ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, v ω r x ≤ u ω r x)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0) {p : ℝ} :
    let Q := P[|E]
    let M (r : ℝ) (ω : Ω) := ∫ x, u ω r x - v ω r x
    let S (r : ℝ) (ω : Ω) := ∫ s in a..r, ∫ x, b ω s x - c ω s x
    (∀ᵐ ω ∂Q, ∀ᵐ x ∂volume, u ω a x = v ω a x) →
    (∀ r ∈ Icc a (a + m), ∀ᵐ ω ∂Q, 0 ≤ S r ω ∧ S r ω ≤ 2 * m) →
    p * m ≤ (∫ ω, S (a + m) ω ∂Q) →
    MemLp (M (a + m)) 2 Q ∧ p * m ≤ (∫ ω, M (a + m) ω ∂Q) ∧
      (∫ ω, M (a + m) ω ^ 2 ∂Q) ≤ 12 * m ^ 2 := by
  intro Q M S hAgree hBudget hMean
  let t := a + m
  have hat : a ≤ t := le_add_of_nonneg_right hm.le
  have hQ : Q ≪ P := cond_absolutelyContinuous
  obtain ⟨g, hg, _, hJ⟩ := U.exists_response_mass_process hη ha hat hf hfI V V V
    hb hc hc hc hbi hci hci hci hPosU hPosV hPosV hPosV
  have hVal : g.val =
      (timeCut Ω a)ᶜ.indicator ((timeCut Ω t).indicator (fun p =>
        regularizedCoeff η (u p.1 p.2.1 p.2.2) - regularizedCoeff η (v p.1 p.2.1 p.2.2))) := by
    simpa only [sub_self, add_zero] using hg
  have hG₀ (p : Ω × SpaceTime) (hp : p.2.1 ∈ Ioc 0 a) : g.val p = 0 := by
    rw [hVal, indicator_of_notMem]
    exact fun h => h ⟨mem_univ _, hp, mem_univ _⟩
  have hM₀ : M a =ᵐ[Q] 0 := by
    filter_upwards [hAgree] with ω h
    exact (integral_congr_ae (h.mono fun _ hx => sub_eq_zero.mpr hx)).trans (integral_zero _ _)
  have hMass (r : ℝ) (hr : r ∈ Icc a t) :
      M r =ᵐ[Q] fun ω => S r ω + W.walshProcess g r ω := by
    filter_upwards [hQ.ae_le (hJ r hr), hM₀] with ω hw h₀
    have he : M r ω = M a ω + W.walshProcess g r ω + S r ω := by
      change (∫ x, (u ω r x - v ω r x) + (v ω r x - v ω r x)) =
        (∫ x, (u ω a x - v ω a x) + (v ω a x - v ω a x)) +
          W.walshProcess g r ω + ∫ s in a..r, ∫ x, (b ω s x - c ω s x) + (c ω s x - c ω s x) at hw
      simpa only [M, S, sub_self, add_zero] using hw
    change M a ω = (0 : ℝ) at h₀
    rw [he, h₀, zero_add, add_comm]
  have hSm (r : ℝ) (hr : r ∈ Icc a t) : Measurable (S r) := by
    rw [show S r = (fun ω => ∫ s in a..r, ∫ x, b ω s x - c ω s x) from rfl]
    simp only [intervalIntegral.integral_of_le hr.1]
    have hProd : Measurable (fun z : (Ω × ℝ) × ℝ => b z.1.1 z.1.2 z.2 - c z.1.1 z.1.2 z.2) :=
      ((hb.sub hc).mono F.predictable_le le_rfl).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact hProd.stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable
  have hRate (r : ℝ) (hr : r ∈ Ioc a t) : ∀ᵐ ω ∂Q, g.crossRate g ω r ≤ M r ω := by
    have ht : r ∈ Ioc 0 t := ⟨ha.trans hr.1, hr.2⟩
    have hU := (U.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI hb hbi (hPosU r ht)).1
    have hV := (V.integrable_and_integral_spatial_field ht.1 ht.2 hf hfI hc hci (hPosV r ht)).1
    filter_upwards [hQ.ae_le hU.prod_right_ae, hQ.ae_le hV.prod_right_ae,
      hQ.ae_le (hOrd r ⟨hr.1.le, hr.2⟩)] with ω hu hv ho
    have hEq (x : ℝ) : g.val (ω,r,x) =
        regularizedCoeff η (u ω r x) - regularizedCoeff η (v ω r x) := by
      have hn : (ω,r,x) ∉ timeCut Ω a := fun h => hr.1.not_ge h.2.1.2
      have ht' : (ω,r,x) ∈ timeCut Ω t := ⟨mem_univ _, ht, mem_univ _⟩
      rw [hVal, indicator_of_mem (mem_compl hn), indicator_of_mem ht']
    unfold PredictableL2.crossRate
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => mul_self_nonneg _) (hu.sub hv)
    filter_upwards [ho] with x hx
    change g.val (ω,r,x) * g.val (ω,r,x) ≤ u ω r x - v ω r x
    rw [hEq, ← pow_two]
    exact regularizedCoeff_ordered_gap hη hx
  exact W.selected_initial_mass_moments_of_walsh ha.le hm hE hEP g hG₀ hSm hBudget hMass hRate hMean

end SBM
