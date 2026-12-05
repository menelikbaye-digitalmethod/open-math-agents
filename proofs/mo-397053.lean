import OMAStatements.S_mo_397053
import Mathlib

/-!
# The orbit of `(0, 1)` under `(a, b) ↦ (b, a + b)` is the Fibonacci sequence

Induction on `n`, using `fib (n + 2) = fib n + fib (n + 1)`.
-/

open OMA.S_mo_397053 in
theorem OMA.solution : type_of% @OMA.S_mo_397053.main := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    show (Nat.fib (k + 1), Nat.fib k + Nat.fib (k + 1)) = (Nat.fib (k + 1), Nat.fib (k + 1 + 1))
    rw [Nat.fib_add_two]
