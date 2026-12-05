import Mathlib

/-!
# A327295: Numbers k such that e(k) > 1 and k == e(k) (mod lambda(k)), where e(k) = A051903(k) is the maximum exponent in the prime factorization of k.

Source: https://oeis.org/A327295
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A327295 (Thomas Ordowski, Dec 05 2019), conjecture in
the comments: Conjecture: there are no composite numbers m > 4 such that m == e(m) (mod phi(m)).

Conventions:
* The sequence has offset 1 (data 4, 12, 16, 48, 80, 112, 132, 208, 240, 1104, 1456, 1892, ...).
* e(m) = A051903(m) is the maximum exponent in the prime factorization of m, `(m.primeFactors).sup
  m.factorization`; phi is `Nat.totient`; the congruence is `Nat.ModEq`. Composite means not prime
  (m > 4 excludes 0 and 1).
-/

namespace OMA.S_oeis_a327295

/-- The largest exponent in the prime factorization of m (A051903). -/
def e (m : ℕ) : ℕ := m.primeFactors.sup m.factorization

/-- The conjecture recorded in A327295. -/
theorem main : ∀ m : ℕ, 4 < m → ¬ m.Prime → ¬ m ≡ e m [MOD Nat.totient m] := by
  sorry

end OMA.S_oeis_a327295
