import Mathlib

/-!
# Four consecutive primes whose product plus one is a square

Source: https://mathoverflow.net/questions/295632
Author: Konstantinos Gaitanas

The conjecture is that only finitely many starting indices give a
square. Each starting index fixes the entire quadruple, and there is
at most one nonnegative square root.
-/

namespace OMA.S_mo_295632

theorem main :
    {n : ℕ | ∃ x : ℕ, x ^ 2 =
      Nat.nth Nat.Prime n * Nat.nth Nat.Prime (n + 1) *
        Nat.nth Nat.Prime (n + 2) * Nat.nth Nat.Prime (n + 3) + 1}.Finite := by
  sorry

end OMA.S_mo_295632
