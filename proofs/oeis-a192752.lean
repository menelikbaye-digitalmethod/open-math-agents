import OMAStatements.S_oeis_a192752
import Mathlib

open Polynomial OMA.S_oeis_a192752 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192752.main := fun n => by
  have m : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  have ⟨s, hs⟩ : ∃ s, p n = (X ^ 2 - X - 1) * s + (C ((Nat.fib (n + 3) : ℤ) + 5 * Nat.fib (n + 2) - 2 * Nat.fib (n + 1) - 4) +
      C ((Nat.fib (n + 4) : ℤ) + 5 * Nat.fib (n + 3) - 2 * Nat.fib (n + 2) - 4 * n - 11) * X) := by
    induction n with
    | zero => exact ⟨0, by simp [p, Nat.fib_add_two]⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨X * s + C ((Nat.fib (n + 4) : ℤ) + 5 * Nat.fib (n + 3) - 2 * Nat.fib (n + 2) - 4 * n - 11),
        by simp [p, hs, Nat.fib_add_two]; ring⟩
  rw [a, hs, add_modByMonic, self_mul_modByMonic m, (modByMonic_eq_self_iff m).2
    ((show degree _ ≤ 1 by compute_degree).trans_lt (by
      rw [show (X ^ 2 - X - 1 : ℤ[X]).degree = 2 by compute_degree!]
      norm_num))]
  simp [-eq_intCast, coeff_C]
  ring
