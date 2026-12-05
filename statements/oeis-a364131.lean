import Mathlib

/-!
# OEIS A364131: numbers k with A348717(sigma(k)) dividing A348717(k)

Source: https://oeis.org/A364131
Credit: Sudharsan Rajendiran

A364131 lists the numbers `k` for which A348717(k) is a multiple of A348717(sigma(k)). Here
A348717(1) = 1 and, for `n > 1` with `n = Product_j prime(p_j)^(e_j)` (prime indices
`p_1 < ... < p_o`), A348717(n) = Product_j prime(p_j + 1 - p_1)^(e_j): the prime indices are shifted
down so that the least prime factor becomes 2. The entry conjectures that all terms apart from
`a(2) = 2` are squares, i.e. every `k ≥ 1` in the sequence is `2` or a perfect square.

Conventions: the 0-based index of a prime `p` is `Nat.primeCounting' p` (the number of primes
below `p`) and the prime with 0-based index `i` is `Nat.nth Nat.Prime i`, so prime(p_j + 1 - p_1)
is `Nat.nth Nat.Prime (primeCounting' p - primeCounting' (minFac n))`. The product runs over
`Nat.factorization`; for `n = 1` it is empty and gives `1`. `sigma = ArithmeticFunction.sigma 1`.
-/

namespace OMA.S_oeis_a364131

open ArithmeticFunction

/-- A348717(n): shift the prime indices of `n` down so that its least prime factor becomes `2`. -/
noncomputable def r (n : ℕ) : ℕ :=
  n.factorization.prod fun p e =>
    Nat.nth Nat.Prime (Nat.primeCounting' p - Nat.primeCounting' n.minFac) ^ e

/-- Membership in A364131: `A348717(sigma(k))` divides `A348717(k)`. -/
def InSeq (k : ℕ) : Prop := 1 ≤ k ∧ r (sigma 1 k) ∣ r k

theorem main : ∀ k : ℕ, InSeq k → k = 2 ∨ IsSquare k := by
  sorry

end OMA.S_oeis_a364131
