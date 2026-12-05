import OMAStatements.S_arxiv_2604_00376
import Mathlib

/-!
Proof of arxiv-2604.00376. The unit ball of `ℝ³` has volume `4π/3 > 4πa`. For the boundary
value problem, the flux satisfies `flux(0) = 0`, `flux' = -r²` on `(0,1)` and `flux' = 0` on
`(1,R)`, so by the mean value theorem `flux(1) = -1/3` and `flux(R) = -1/3`. The outer condition
then reads `(1/3)/R² = a/R¹⁰`, i.e. `a = R⁸/3 > 1/3`, a contradiction.
-/

open OMA.S_arxiv_2604_00376

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00376.main := by
  intro a ha0 ha1
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    nlinarith [Real.pi_pos]
  · intro R hR ⟨profile, flux, _, hfc, h0, _, hd1, hd2, _, hout⟩
    -- flux on [0,1]
    have hg : flux 1 = -1 / 3 := by
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun r => flux r + r ^ 3 / 3)
        (fun _ => (0 : ℝ)) (zero_lt_one)
        ((hfc.mono (Set.Icc_subset_Icc le_rfl hR.le)).add (by fun_prop))
        (fun r hr => by
          have h := (hd1 r hr).add ((hasDerivAt_pow 3 r).div_const 3)
          have e : -r ^ 2 + ((3 : ℕ) : ℝ) * r ^ (3 - 1) / 3 = 0 := by norm_num
          rw [e] at h
          exact h)
      simp only [h0] at hc
      field_simp at hc
      linarith
    have hR' : flux R = flux 1 := by
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope flux (fun _ => (0 : ℝ)) hR
        (hfc.mono (Set.Icc_subset_Icc zero_le_one le_rfl)) (fun r hr => hd2 r hr)
      have hne : R - 1 ≠ 0 := by linarith
      rw [eq_div_iff hne, zero_mul] at hc
      linarith
    rw [hR', hg] at hout
    have hR2 : 0 < R ^ 2 := by positivity
    have hR10 : 0 < R ^ 10 := by positivity
    rw [abs_div, abs_of_pos hR2, show |(-1 / 3 : ℝ)| = 1 / 3 by norm_num] at hout
    have h8 : 1 < R ^ 8 := one_lt_pow₀ hR (by norm_num)
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)] at hout
    have : R ^ 10 = R ^ 8 * R ^ 2 := by ring
    rw [this] at hout
    nlinarith
