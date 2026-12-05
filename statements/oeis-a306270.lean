import Mathlib

/-!
# A306270: Composite numbers k such that b^(k(k-1)) == 1 (mod k^2) for every b coprime to k.

Source: https://oeis.org/A306270
Credit: @Squee451

Data: 4, 6, 12, 20, 21, 28, 42, 52, 60, 66, 84, 105, 156, 165, 186, 220, 231, 273, 276, 301, ...

Conjecture (Thomas Ordowski, Jul 19 2020, in the entry's comments): all semiprimes > 4 in this
sequence are in A190275.
(A190275: Semiprimes of the form p*(p^2 - p + 1): 6, 21, 301, 2041, 296341, ... The semiprimes in
the data above are 4, 6 = 2*3, 21 = 3*7 and 301 = 7*43.)

Conventions.
* A semiprime is a product of two primes, equal or not.
* `InSequence k`: `k` is composite and `b^(k(k-1)) ≡ 1 (mod k^2)` for every natural number `b`
  coprime to `k` (every residue class coprime to `k` contains such a `b`).
* A term of A190275 is a number `p * (p^2 - p + 1)` with `p` and `p^2 - p + 1` both prime. For a
  prime `p` the natural subtraction `p^2 - p` is the ordinary one.
-/

namespace OMA.S_oeis_a306270

/-- Membership in A306270. -/
def InSequence (k : ℕ) : Prop :=
  1 < k ∧ ¬ k.Prime ∧ ∀ b : ℕ, b.Coprime k → b ^ (k * (k - 1)) ≡ 1 [MOD k ^ 2]

theorem main : ∀ k p q : ℕ, p.Prime → q.Prime → k = p * q → 4 < k → InSequence k →
    ∃ r : ℕ, r.Prime ∧ (r ^ 2 - r + 1).Prime ∧ k = r * (r ^ 2 - r + 1) := by
  sorry

end OMA.S_oeis_a306270
