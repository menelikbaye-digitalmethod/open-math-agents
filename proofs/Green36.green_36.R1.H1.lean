import OMAReductions.R_Green36_green_36_R1

-- Credit: @Oceanswave
/-! Automatic group-order lower bound and `1 / d` precision bridge (`Green36.green_36.R1.H1`). -/

open Filter
open scoped Pointwise Classical

theorem OMA.solution : OMA.R_Green36_green_36_R1.H1 := by
  intro h2 ε hε
  let d : ℕ := ⌈1 / ε⌉₊ + 1
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h1d_le : (1 : ℝ) / (d : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈1 / ε⌉₊ ≤ d by omega))
    rw [div_le_iff₀ hdpos]
    have h2' := (div_le_iff₀ hε).mp h1
    linarith
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hnN, hn1, H, hGrp, hFin, A, B, hHup, hABlo, hprop⟩ := h2 d (max N 1) hd1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlow_mono : (n : ℝ) ^ (2 - ε) ≤ (n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hup_mono : (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) ≤ (n : ℝ) ^ (2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  haveI : Fintype H := Fintype.ofFinite H
  let i0 : Fin n := ⟨0, hn1⟩
  have hsum_le_H : (A i0).card * (B i0).card ≤ Nat.card H := by
    rw [← hprop.1 i0, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ (A i0 + B i0)
  have hHlo : (n : ℝ) ^ (2 - ε) ≤ (Nat.card H : ℝ) := by
    have h1 : (n : ℝ) ^ (2 - ε) ≤ ((A i0).card : ℝ) * ((B i0).card : ℝ) :=
      hlow_mono.trans (hABlo i0)
    have h2' : ((A i0).card : ℝ) * ((B i0).card : ℝ) ≤ (Nat.card H : ℝ) := by
      exact_mod_cast hsum_le_H
    exact h1.trans h2'
  refine ⟨n, (le_max_left N 1).trans hnN, H, hGrp, hFin, A, B, hHlo, hHup.trans hup_mono, ?_, hprop⟩
  intro i
  exact hlow_mono.trans (hABlo i)
