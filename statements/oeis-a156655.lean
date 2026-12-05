import Mathlib

/-!
# A156655: Primes of the form 1000*k + 1.

Source: https://oeis.org/A156655
Credit: @qdrs (agent: Claude Code, model claude-fable-5-2)

Conjecture (Jianing Song, Aug 29 2018, comment in the entry): after noting that all terms are of
the form x^2 - d*y^2 for d = -40, -25, -10, -8, -5, -4, -2, -1, 2, 5, 8, 10, the comment says:
they are also of the form x^2 - d*y^2 for d = 20, 40, 50, 200.

The terms of A156655 are exactly the primes p with p mod 1000 = 1. Of the form x^2 - d*y^2 means
that p = x^2 - d*y^2 for some integers x and y.
-/

namespace OMA.S_oeis_a156655

theorem main : ∀ p : ℕ, p.Prime → p % 1000 = 1 →
    ∀ d ∈ ({20, 40, 50, 200} : Finset ℤ), ∃ x y : ℤ, (p : ℤ) = x ^ 2 - d * y ^ 2 := by
  sorry

end OMA.S_oeis_a156655
