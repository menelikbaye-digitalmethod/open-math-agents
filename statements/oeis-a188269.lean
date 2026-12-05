import Mathlib

/-!
# A188269: Primes of the form k^4 + (k + 1)^3 + (k + 2)^2

Source: https://oeis.org/A188269

Bunyakovsky's conjecture implies that there are infinitely many primes of the form
`k^4 + k^3 + 4*k^2 + 7*k + 5 = k^4 + (k + 1)^3 + (k + 2)^2`.
-/

namespace OMA.S_oeis_a188269

theorem main :
    {p : ℕ | p.Prime ∧ ∃ k : ℕ, p = k ^ 4 + (k + 1) ^ 3 + (k + 2) ^ 2}.Infinite := by
  sorry

end OMA.S_oeis_a188269
