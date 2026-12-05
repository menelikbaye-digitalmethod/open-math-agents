import OMAStatements.S_mo_367997
import Mathlib

open OMA.S_mo_367997

theorem OMA.pc367997 (n : ℕ) (hn : 2 ≤ n) : Nat.primeCounting n < n ∧ 0 < Nat.primeCounting n := by
  constructor
  · have hs : Nat.primesLE n ⊆ Finset.Icc 2 n := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      simp only [Finset.mem_Icc]
      exact ⟨hp.2.two_le, hp.1⟩
    have h := Finset.card_le_card hs
    rw [Nat.primesLE_card_eq_primeCounting] at h
    simp at h
    omega
  · rw [Nat.pos_iff_ne_zero, Ne, Nat.primeCounting_eq_zero_iff]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_367997.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [a]
    by_cases h : n ≤ max 1 1
    · rw [dif_pos h]
      simp at h
      omega
    · rw [dif_neg h]
      have hn2 : 2 ≤ n := by
        simp at h
        omega
      obtain ⟨h1, h2⟩ := OMA.pc367997 n hn2
      rw [ih _ h1 h2, ih _ (by omega) (by omega)]
      omega
