import Mathlib

/-!
# A138511: Semiprimes p*q, p^2 < q

Source: https://oeis.org/A138511

Name (from the entry): "Semiprimes where the larger prime factor is greater than the square
of the smaller prime factor, short: semiprimes p*q, p^2 < q."

Claim (from the entry, Antti Karttunen, Dec 17 2014, edited Jan 01 & 04 2014 [sic]):
"Semiprimes p*q, p < q, such that the smallest r for which r^k <= p and q < r^(k+1)
[for some k >= 0] is q+1, and thus k = 0. [...] This condition forces the larger prime
factor q to be greater than the square of the smaller prime factor because otherwise the
opposite condition given in A251728 would hold."

Formalization notes.
* `inSeq m` is the %N definition: m = p * q with p <= q primes and p^2 < q.
* `S p q` is the set of r for which r^k <= p and q < r^(k+1) for some k >= 0; it always
  contains q + 1 (take k = 0), and the smallest such r is `sInf (S p q)`.
* The claim is that A138511 is exactly the set of products p * q of primes p < q with
  `sInf (S p q) = q + 1`; it is stated as an equivalence for every natural number m.
-/

namespace OMA.S_oeis_a138511

/-- Membership in A138511: m = p * q with primes p <= q and p^2 < q. -/
def inSeq (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ m = p * q ∧ p ^ 2 < q

/-- The r with r^k <= p and q < r^(k+1) for some k >= 0. -/
def S (p q : ℕ) : Set ℕ := {r : ℕ | ∃ k : ℕ, r ^ k ≤ p ∧ q < r ^ (k + 1)}

theorem main : ∀ m : ℕ, inSeq m ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ m = p * q ∧ sInf (S p q) = q + 1 := by
  sorry

end OMA.S_oeis_a138511
