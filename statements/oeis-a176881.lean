import Mathlib

/-!
# A176881: Differences p - q for products of two distinct primes p > q

Source: https://oeis.org/A176881

Under Polignac's conjecture, every even positive integer occurs infinitely many times as `p - q`
for distinct primes `q < p`.
-/

namespace OMA.S_oeis_a176881

theorem main :
    ∀ k : ℕ, 1 ≤ k → {q : ℕ | q.Prime ∧ (q + 2 * k).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a176881
