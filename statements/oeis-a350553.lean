import Mathlib

/-!
# A350553: a(n) is the smallest number k for which A000120(k) = A000120(k') = n, or -1 if no such
k exists, where k' is the arithmetic derivative of k (A003415).

Source: https://oeis.org/A350553
Credit: @Squee451

Data (offset 0): 0, 2, 6, 22, 27, 110, 175, 502, 894, 2037, 3775, 8182, 24558, 49142, 98286, ...

Conjecture (in the entry's comments; the entry is by Marius A. Burtea, Jan 24 2022):
a(n) >= 0 for all n.

By the definition, a(n) >= 0 means exactly that the "-1" case does not occur: for every n there
is a number k such that k and its arithmetic derivative k' both have binary weight n. That is what
is stated.

Conventions.
* `wt k` (A000120) is the number of ones in the binary expansion of `k`.
* The arithmetic derivative (A003415): `0' = 1' = 0`, and for `k ≥ 2`,
  `k' = ∑_{p | k} v_p(k) * k/p` over the primes `p` dividing `k`
  (so `p' = 1` for primes, and e.g. `6' = 5`, `22' = 13`, `27' = 27`).
-/

namespace OMA.S_oeis_a350553

/-- Binary weight. -/
def wt (k : ℕ) : ℕ := (Nat.digits 2 k).sum

/-- The arithmetic derivative. -/
def deriv (k : ℕ) : ℕ := ∑ p ∈ k.primeFactors, k.factorization p * (k / p)

theorem main : ∀ n : ℕ, ∃ k : ℕ, wt k = n ∧ wt (deriv k) = n := by
  sorry

end OMA.S_oeis_a350553
