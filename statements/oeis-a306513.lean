import Mathlib

/-!
# A306513: The number of unordered pairs of coprime integers q and r such that phi(q) + phi(r) = 2n.

Source: https://oeis.org/A306513
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A306513 (Robert G. Wilson v, Feb 20 2019): Paul Erdős
and Leo Moser conjectured that, for any even number 2n, there exist integers q and r such that
phi(q) + phi(r) = 2n with gcd(q, r) = 1.

Conventions:
* The sequence has offset 1 (data 1, 1, 5, 7, 12, 10, 19, 18, 20, 21, 35, 32, ...).
* phi is `Nat.totient`; q and r are taken positive (as in the sequence, which counts pairs of
  positive integers), and gcd(q, r) = 1 is `Nat.Coprime q r`. The even number 2n is taken
  positive, n >= 1, matching the offset.
-/

namespace OMA.S_oeis_a306513

/-- The conjecture recorded in A306513. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧
    Nat.totient q + Nat.totient r = 2 * n := by
  sorry

end OMA.S_oeis_a306513
