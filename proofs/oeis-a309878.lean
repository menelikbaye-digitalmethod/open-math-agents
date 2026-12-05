import OMAStatements.S_oeis_a309878
import Mathlib

-- Retains the induction and recurrence argument from PR 39320.
-- The closed-form step uses the conjugation identity from PR 22033.
open OMA.S_oeis_a309878 Complex in
theorem OMA.solution : type_of% @OMA.S_oeis_a309878.main := by
  have h (n : ℕ) : b n = -2*I*(1+I)^n + (-1+I)*n + 2*I := by
    induction n with
    | zero => simp [b]
    | succ n ih =>
      rw [b, ih, pow_succ]
      push_cast
      linear_combination ((n:ℂ)+2) * I_sq
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [a, h, pow_succ]
    ring
  · intro n
    rw [a, re_eq_add_conj, h]
    simp [sub_eq_add_neg, conj_ofNat]
    linear_combination (-(n : ℂ)) * I_sq
