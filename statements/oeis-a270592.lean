import Mathlib

/-!
# OEIS A270592: smallest successive primes p, q with p+1 and q+1 sharing n prime divisors

Source: https://oeis.org/A270592
Credit: Sudharsan Rajendiran

A270592 (offset 0) lists pairs: the smallest pair of successive primes `p(n) < q(n)` such that `p+1`
and `q+1` have `n` distinct prime divisors in common (the known pairs are (2,3), (3,5), (23,29),
(18869,18899), (1588761719,1588761929)). The entry conjectures that
`q(n) - p(n) = prime(n)#`, `prime(n)# ∣ p(n) + 1` and `prime(n)# ∣ q(n) + 1`, where `prime(n)#` is the
product of the first `n` primes.

Conventions: as in the PARI program of the entry, the number of common distinct prime divisors is
exactly `n`. Successive primes means `q` is the next prime after `p`. Smallest pair means smallest
`p` (which determines `q`). The claim is stated for every `n` for which such a pair exists.
`prime(n)#` is `∏ i ∈ range n, Nat.nth Nat.Prime i` (equal to 1 for `n = 0`).
-/

namespace OMA.S_oeis_a270592

/-- `p < q` are consecutive primes. -/
def Succ (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

/-- `p, q` are consecutive primes and `p + 1`, `q + 1` have exactly `n` common prime divisors. -/
def Good (n p q : ℕ) : Prop :=
  Succ p q ∧ ((p + 1).primeFactors ∩ (q + 1).primeFactors).card = n

/-- The primorial `prime(n)#`: the product of the first `n` primes. -/
noncomputable def prim (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

theorem main : ∀ n p q : ℕ, Good n p q → (∀ p' q' : ℕ, Good n p' q' → p ≤ p') →
    q - p = prim n ∧ prim n ∣ p + 1 ∧ prim n ∣ q + 1 := by
  sorry

end OMA.S_oeis_a270592
