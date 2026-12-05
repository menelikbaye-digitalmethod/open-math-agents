import Mathlib

/-!
# A097977: Smallest prime p such that p + n is a product of n distinct primes

Source: https://oeis.org/A097977

Under Dickson's conjecture, for every `n >= 1` there exists a prime `p` such that `p + n` is the
product of exactly `n` distinct primes (i.e. squarefree with `n` prime factors).
-/

namespace OMA.S_oeis_a097977

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ Squarefree (p + n) ∧ (p + n).primeFactors.card = n := by
  sorry

end OMA.S_oeis_a097977
