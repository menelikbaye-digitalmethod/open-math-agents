import Mathlib

/-!
# OEIS A347840: A surjective map of the positive numbers congruent to 5 modulo 8 (A004770)
to the positive numbers congruent to 1, 3, or 7 modulo 8 (A047529).

Source: https://oeis.org/A347840

Conjecture: each term a(n) is less than 2n.
-/

namespace OMA.S_oeis_a347840

/-- Fuel-based recursion: a(n) = a((n+1)/4) if n = 3 mod 4, else 2n-1. -/
def aAux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => if n % 4 = 3 then aAux k ((n + 1) / 4) else 2 * n - 1

/-- A347840 with offset 1. -/
def a (n : ℕ) : ℕ := aAux n n

theorem main : ∀ n : ℕ, 1 ≤ n → a n < 2 * n := by
  sorry

end OMA.S_oeis_a347840
