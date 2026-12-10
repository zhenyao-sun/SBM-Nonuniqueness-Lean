import SBM.SelectionLaterResponseBounds

open SBM.SelectionLaterResponseBounds

namespace SBM

/-- The same observation window works for the physical moving radii
in both the Gaussian tail and the interior error. -/
theorem exists_positive_response_window {b θ β κ low high K L : ℝ}
    (hb : 0 < b) (hθ : 2*θ < 1) (hPow : 0 < θ*β-(1+κ)) (hL : 0 ≤ L) :
    ∃ H : ℝ, 0 < H ∧ H < 1/3 ∧ ∀ m s : ℝ, 0 < m → m < H → H ≤ s → s ≤ 2*H →
      let h := m+s
      1/10 + (L+Real.sqrt 2)*Real.exp (-min (b/4) (1/16)*(h^θ)^2/h) +
        (high/low)*K*h^(θ*β-(1+κ)) ≤ 1/2 := by
  have hc : 0 < min (b/4) (1/16) := lt_min (by positivity) (by norm_num)
  obtain ⟨H,hH,hHsmall,hBound⟩ := exists_response_window (γ := 1-2*θ)
    (by linarith) hPow hc (show 0 ≤ L+Real.sqrt 2 by positivity) (D := high/low*K)
  refine ⟨H,hH,hHsmall,?_⟩
  intro m s hm hmH hsH hs₂ h
  have hh : 0 < h := add_pos hm (hH.trans_le hsH)
  have hR : (h^θ)^2/h = h^(-(1-2*θ)) := by
    have he : (h^θ)^2 = h^(θ*(2 : ℝ)) := by rw [Real.rpow_mul hh.le]; norm_num
    rw [div_eq_mul_inv, he, ← Real.rpow_neg_one, ← Real.rpow_add hh]
    congr 1
    ring
  have hExp : -min (b/4) (1/16)*(h^θ)^2/h = -min (b/4) (1/16)*h^(-(1-2*θ)) := by
    rw [← hR]
    ring
  rw [hExp]
  exact hBound m s hm hmH hsH hs₂

end SBM
