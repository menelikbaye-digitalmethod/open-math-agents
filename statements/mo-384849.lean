import Mathlib

/-!
# There are infinitely many primes

The question starts from Elkies' theorem that an elliptic curve over `ℚ` has infinitely many supersingular
primes. Formalized here: the classical statement it strengthens: there are primes beyond every bound.

Source: https://mathoverflow.net/questions/384849
-/

namespace OMA.S_mo_384849

theorem main : ∀ n : ℕ, ∃ p, n ≤ p ∧ p.Prime := by
  sorry

end OMA.S_mo_384849
