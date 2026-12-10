import SBM.TerminalResponseAnnularControl
import SBM.RegularizedInteriorResponse
import SBM.CenteredMovingInteriorTest

open Filter MeasureTheory ProbabilityTheory Set
open SBM.SelectionInteriorCutoff

namespace SBM.TerminalFourFieldResponse

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {F : StochasticBasis Ω P} {W : WhiteNoise F}
variable {η a T : ℝ} {f : ℝ → ℝ} {d : BoundedPredictableField F}
variable {VPlus VMinus : RegularizedReplayState W η d}

set_option maxHeartbeats 3000000 in
/-- The moving-cutoff response error for the four actual mild fields.
The choice of cutoff is fixed uniformly in the mesh and center. -/
theorem moving_cutoff_error
    (R : TerminalFourFieldResponse W η a T f VPlus VMinus)
    (hη : 0 ≤ η) (ha : 0 < a) (haT : a ≤ T) (hf : Measurable f) (hfI : Integrable f)
    {H B : ℝ}
    (hP : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-B) B → R.plus.control z r x = 0)
    (hM : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-B) B → R.minus.control z r x = 0)
    (hFP : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-B) B → VPlus.control z r x = 0)
    (hFM : ∀ z r x, 0 < r → (r,x) ∉ Ioc 0 H ×ˢ Icc (-B) B → VMinus.control z r x = 0)
    {τ : Ω → ℝ} (hτ : IsStoppingTime F.filtration τ) (hτa : ∀ ω, a ≤ τ ω)
    {E : Set Ω} (hE : MeasurableSet[F.filtration a] E) (hEP : P E ≠ 0)
    {A M : ℝ → Ω → ℝ} {d₀ : Ω → ℝ}
    (hA : Martingale A F.filtration P) (hA₀ : ∀ r ω, 0 ≤ A r ω)
    (hAT : (∫ ω, A T ω ∂P) = 1) (hAa : A a =ᵐ[P] 1)
    (hEQ : likelihoodMeasure P (A T) E ≠ 0)
    (hMm : ∀ r ∈ Ioc a T, Measurable[F.filtration r] (M r))
    (hMjoint : Measurable (fun z : Ω × ℝ => M z.2 z.1))
    (hd₀ : Measurable d₀) {B₀ : ℝ} (hdB : ∀ ω, ‖d₀ ω‖ ≤ B₀)
    (hAM : ∀ ω ∈ E, ∀ r ∈ Ioc a T, A r ω = d₀ ω * M r ω)
    {m θ β κ c₀ Ls Lann Lmass M₀ center : ℝ}
    (hm : 0 < m) (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ 1) (hh : m+(T-a) ≤ 1)
    (hc₀ : 0 < c₀) (hq : 0 ≤ 1+κ) (hLs : 0 ≤ Ls) (hLann : 0 ≤ Lann) (hLmass : 0 ≤ Lmass)
    (hPow : 0 < θ*β-(1+κ)) (hM₀ : 0 ≤ M₀) (hStart : ∀ ω ∈ E, 1 ≤ M₀ * d₀ ω)
    (Vstop : ℝ → Ω → ℝ) :
    let P₀ := P[|E]
    let Q₀ := (likelihoodMeasure P (A T))[|E]
    let h (r : ℝ) := m+(r-a)
    let rad (r : ℝ) := h r ^ θ
    let χ (r x : ℝ) := movingCutoff interiorCutoffProfile m θ (r-a) (x-center)
    (∀ ω ∈ E, ∀ r ∈ Ioc a T, r ≤ τ ω → c₀*h r^(1+κ) ≤ M r ω) →
    (∀ᵐ ω ∂Q₀, ∀ r ∈ Icc a T,
      (∫ p in Ioc a r ×ˢ {x : ℝ | |x-center| ≤ 2*rad r}, |R.source ω p.1 p.2| ∂intensity) ≤
        Ls*h r^(θ*β)) →
    (∀ᵐ ω ∂Q₀, (∫ p in Ioc a T ×ˢ (univ : Set ℝ), |R.source ω p.1 p.2| ∂intensity) ≤ Ls) →
    (∀ r ∈ Icc a T, ∀ᵐ ω ∂Q₀, Integrable (R.gap ω r)) →
    (∀ r ∈ Ioc a T, Integrable (Vstop r) Q₀ ∧ 0 ≤ᵐ[Q₀] Vstop r ∧ (∫ ω, Vstop r ω ∂Q₀) ≤ Lmass) →
    (∀ r ∈ Ioc a T, ∀ᵐ ω ∂Q₀, r ≤ τ ω → (∫ x, R.gap ω r x) = Vstop r ω) →
    (∀ r ∈ Ioc a T, (∫ ω in {ω | r < τ ω},
      (∫ x in {x | rad r ≤ |x-center| ∧ |x-center| ≤ 2*rad r}, R.gap ω r x) ∂Q₀) ≤
        Lann*h r^(θ*β)) →
    ∀ (Cgen : ℝ), 0 ≤ Cgen →
    CenteredMovingInteriorTestFamily Cgen →
    ∀ t ∈ Icc a T,
      (∫ ω in {ω | t < τ ω}, (∫ x, χ t x * R.gap ω t x) ∂P₀) ≤
        M₀ * (Ls*2^(1+κ)/(c₀*(1-(1/2 : ℝ)^(θ*β-(1+κ)))) +
          Cgen*Lann/(c₀*(θ*β-(1+κ)))) * h t^(θ*β-(1+κ)) := by
  intro P₀ Q₀ h rad χ hFloor hLocal hTotal hInt hStop hActive hAnn Cgen hCgen hTest t ht
  obtain ⟨ψ,ψt,BD,L,K,R₀,hψ,hψt,hLap,hDiff,hTime,hψB,hDer,hSupp,hEq,hψSupp,hGen⟩ :=
    hTest hm hθ hθ' haT hh center
  have hU := R.upperPlus_mild
  have hV := R.plus_mild
  have hX := R.upperMinus_mild
  have hY := R.frozenMinus_mild
  have hb := R.plus.source_predictable.max VPlus.source_predictable
  have hc := R.plus.source_predictable
  have hd := R.minus.source_predictable.max VMinus.source_predictable
  have he := VMinus.source_predictable
  obtain ⟨hbi,hci,hdi,hei⟩ := R.source_integrability hη hP hM hFP hFM
  have hSlice (r : ℝ) : Measurable (fun z : Ω × ℝ => R.gap z.1 r z.2) :=
    (((hU.predictable.sub hV.predictable).add (hX.predictable.sub hY.predictable)).mono
      F.predictable_le le_rfl).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hPos (r : ℝ) (hr : r ∈ Icc a T) : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, 0 ≤ R.gap ω r x := by
    have hMeas : MeasurableSet {z : Ω × ℝ | 0 ≤ R.gap z.1 r z.2} :=
      measurableSet_le measurable_const (hSlice r)
    exact (Measure.ae_ae_comm (μ := P) (ν := volume) hMeas).2
      (ae_of_all _ fun x => (R.gap_bounds hη r ⟨ha.le.trans hr.1,hr.2⟩ x).mono fun _ hw => hw.1)
  have hZero : ∀ᵐ ω ∂P₀, ∀ᵐ x ∂volume, R.gap ω a x = 0 := by
    have hMeas : MeasurableSet {z : Ω × ℝ | R.gap z.1 a z.2 = 0} :=
      measurableSet_eq_fun (hSlice a) measurable_const
    exact cond_absolutelyContinuous.ae_le
      ((Measure.ae_ae_comm (μ := P) (ν := volume) hMeas).2 (ae_of_all _ R.gap_zero))
  have hQ := (withDensity_absolutelyContinuous P (fun ω => ENNReal.ofReal (A T ω)))
  have hQ₀P : Q₀ ≪ P := cond_absolutelyContinuous.trans hQ
  have hSub (r : ℝ) (hr : r ∈ Ioc a t) : r ∈ Ioc a T := ⟨hr.1,hr.2.trans ht.2⟩
  have hBudget : ∀ᵐ ω ∂Q₀, (∫ p in Ioc a t ×ˢ (univ : Set ℝ), |R.source ω p.1 p.2| ∂intensity) ≤ Ls := by
    have hSrc : Integrable (fun p : Ω × SpaceTime => R.source p.1 p.2.1 p.2.2) (P.prod intensity) :=
      (hbi.sub hci).add (hdi.sub hei)
    filter_upwards [hTotal,hQ₀P.ae_le hSrc.prod_right_ae] with ω hB hi
    exact (setIntegral_mono_set hi.abs.integrableOn (ae_of_all _ fun _ => abs_nonneg _)
      (Set.prod_mono (Ioc_subset_Ioc_right ht.2) le_rfl).eventuallyLE).trans hB
  have hError := hU.interior_response_of_selected_slices hη ha ht.1 ht.2 hf hfI hV hX hY
    hb hc hd he hbi hci hdi hei hψ hψt hLap hDiff hTime
    (fun r x => (abs_of_nonneg (hψB r x).1).trans_le (hψB r x).2)
    (fun r x => (hDer r x).1) (fun r x => (hDer r x).2.1) (fun r x => (hDer r x).2.2) hSupp
    hτ hτa hE hEP hA hA₀ hAT hAa hEQ (fun r hr => hMm r (hSub r hr)) hMjoint hd₀ hdB
    (fun ω hω r hr => hAM ω hω r (hSub r hr)) hm hθ hc₀ hq hLs hCgen hLann hLmass hPow hM₀ hStart
    Vstop hψB (fun r hr => hψSupp r ⟨hr.1,hr.2.trans ht.2⟩) (fun r hr => hGen r (hSub r hr))
    (fun r hr => hPos r ⟨hr.1,hr.2.trans ht.2⟩) hZero
    (fun ω hω r hr => hFloor ω hω r (hSub r hr))
    (hLocal.mono fun _ hω r hr => hω r ⟨hr.1,hr.2.trans ht.2⟩) hBudget
    (fun r hr => hInt r (Ioc_subset_Icc_self (hSub r hr)))
    (fun r hr => ⟨(hStop r (hSub r hr)).1,(hStop r (hSub r hr)).2.1⟩)
    (fun r hr => (hStop r (hSub r hr)).2.2)
    (fun r hr => hActive r (hSub r hr)) (fun r hr => hAnn r (hSub r hr))
  have hχ : χ t = ψ t := funext fun x => (hEq t ht x).symm
  rw [hχ]
  exact hError

end SBM.TerminalFourFieldResponse
