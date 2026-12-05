import Mathlib

/-!
# A181715: Length of the complete Cunningham chain of the second kind starting with prime(n)

Source: https://oeis.org/A181715

Dickson's conjecture implies that for every positive integer `r`, there are infinitely many primes
`p` such that the Cunningham chain of the second kind `p, 2p - 1, ...` starting at `p` has exact
length `r` (the first `r` terms are prime and the `(r + 1)`-th term is not prime).
-/

namespace OMA.S_oeis_a181715

def cunn2 (x : ℕ) : ℕ := 2 * x - 1

theorem main :
    ∀ r : ℕ, 1 ≤ r →
      {p : ℕ | (∀ i < r, (cunn2^[i] p).Prime) ∧ ¬ (cunn2^[r] p).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a181715
