import Mathlib

/-!
# A321611: Number of permutations tau of {1,...,n} such that k^4 + tau(k)^4 is prime for
every k = 1,...,n

Source: https://oeis.org/A321611
Author of the entry: Zhi-Wei Sun, Nov 14 2018.

Conjecture (from the entry): "Conjecture: Each term of the sequence is a positive square."

Formalization notes.
* Offset 1. A permutation of {1,...,n} is an `Equiv.Perm (Fin n)`, with `k : Fin n` standing
  for the number k + 1. `a n` counts the permutations with k^4 + tau(k)^4 prime for all k.
* The conjecture is stated for every n >= 1: a(n) = m^2 for some positive integer m.
-/

namespace OMA.S_oeis_a321611

/-- A321611(n). -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
    ∀ k : Fin n, Nat.Prime (((k : ℕ) + 1) ^ 4 + ((τ k : ℕ) + 1) ^ 4))).card

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 0 < m ∧ a n = m ^ 2 := by
  sorry

end OMA.S_oeis_a321611
