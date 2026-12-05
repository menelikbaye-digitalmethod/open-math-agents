import OMAStatements.S_oeis_a121695
import Mathlib

open OMA.S_oeis_a121695 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121695.main := by
  have S (i : ℕ) : a (2*i+1) + a (2*i+2) = (2*i).factorial * ((2*i+1)*(i+1)) := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      simp [a, mul_add, add_assoc, Nat.factorial_succ, show ∀ c, (2*i+c)/2 = i+c/2 by omega] at ih ⊢
      linear_combination ih
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;>
  simp [b, a, add_assoc, Nat.factorial_succ, show ∀ c, (2*i+c)/2 = i+c/2 by omega]
  · linear_combination (8*i^2+26*i+20:ℤ) * S i
  · linear_combination (8*i^2+34*i+35:ℤ) * S i
