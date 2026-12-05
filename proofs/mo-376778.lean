import OMAStatements.S_mo_376778
import Mathlib

theorem OMA.key376778 (n : ℕ) :
    (Nat.fib (2 * n) : ℤ) * ((Nat.fib (2 * n) : ℤ) + Nat.fib (2 * n + 1)) =
      (Nat.fib (2 * n + 1) : ℤ) ^ 2 - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : Nat.fib (2 * (n + 1)) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Nat.fib_add_two]
    have e2 : Nat.fib (2 * (n + 1) + 1) =
        Nat.fib (2 * n + 1) + (Nat.fib (2 * n) + Nat.fib (2 * n + 1)) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, Nat.fib_add_two,
        show 2 * n + 1 + 1 = 2 * n + 2 by ring, Nat.fib_add_two]
    rw [e1, e2]
    push_cast
    linear_combination ih

theorem OMA.solution : type_of% @OMA.S_mo_376778.main := by
  intro n hn
  have k := OMA.key376778 n
  have e1 : Nat.fib (2 * n + 2) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := Nat.fib_add_two
  have e2 : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + (Nat.fib (2 * n) + Nat.fib (2 * n + 1)) := by
    rw [show 2 * n + 3 = (2 * n + 1) + 2 by ring, Nat.fib_add_two,
      show 2 * n + 1 + 1 = 2 * n + 2 by ring, Nat.fib_add_two]
  have e3 : Nat.fib (2 * n + 1) = Nat.fib (2 * n - 1) + Nat.fib (2 * n) := by
    rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, Nat.fib_add_two,
      show 2 * n - 1 + 1 = 2 * n by omega]
  have e3z : (Nat.fib (2 * n + 1) : ℤ) = (Nat.fib (2 * n - 1) : ℤ) + Nat.fib (2 * n) := by
    exact_mod_cast e3
  constructor
  · rw [e1]
    push_cast
    linear_combination k
  · rw [e2]
    push_cast
    linear_combination k + ((Nat.fib (2 * n) : ℤ) + 2 * Nat.fib (2 * n + 1)) * e3z
