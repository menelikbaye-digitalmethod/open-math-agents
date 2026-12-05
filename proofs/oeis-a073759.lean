import OMAStatements.S_oeis_a073759
import Mathlib

open OMA.S_oeis_a073759

theorem OMA.solution : type_of% @OMA.S_oeis_a073759.main := by
  intro n _
  have p := Nat.minFac_prime (show n ≠ 1 by omega)
  have := Nat.minFac_le (show 0 < n by omega)
  have := Nat.minFac_eq_two_iff n
  have := p.eq_two_or_odd
  rw [halfGap, a, show 2 * ((n - n.minFac) / 2) = n - n.minFac by omega]
  refine le_antisymm (Finset.sup_le fun m h => ?_) ?_
  · simp at h ⊢
    obtain ⟨q, r, s, t⟩ := Nat.Prime.not_coprime_iff_dvd.1 h.2.2
    have := Nat.minFac_le_of_dvd r.two_le t
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub t s)
    omega
  by_cases h : n.Prime
  · simp [h.minFac_eq]
  have : 2 * n.minFac < n := by nlinarith [Nat.minFac_sq_le_self (by omega) h, p.two_le]
  exact Finset.le_sup (f := id) (by simp; refine ⟨by omega, fun d => absurd (Nat.le_of_dvd (by omega) (Nat.dvd_sub d dvd_rfl)) (by omega), fun c => by simp_all [p.coprime_iff_not_dvd, Nat.minFac_dvd]⟩)
