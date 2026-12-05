import Mathlib

/-!
# A250405: Numbers k such that all values of Euler phi (A000010) of all divisors of k are pairwise distinct and represent all proper divisors of k+1.

Source: https://oeis.org/A250405
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A250405 (Jaroslav Krizek, Nov 22 2014): Conjecture:
last term is 4294967295.

Conventions:
* The sequence has offset 1 (data 1, 3, 15, 255, 65535, 4294967295, ...).
* k is a term when {phi(d) : d | k} = {d : d | (k+1), d < k+1} as multisets (as specified in the
  entry): the multiset image of `Nat.divisors k` under `Nat.totient` equals the underlying
  multiset of `Nat.properDivisors (k + 1)` (predicate `T`, for k >= 1).
* `Last term is 4294967295` says that 4294967295 is a term and every term is at most 4294967295.
-/

namespace OMA.S_oeis_a250405

/-- k is a term of A250405. -/
def T (k : ℕ) : Prop :=
  0 < k ∧ (Nat.divisors k).val.map Nat.totient = (Nat.properDivisors (k + 1)).val

/-- The conjecture recorded in A250405. -/
theorem main : T 4294967295 ∧ ∀ k : ℕ, T k → k ≤ 4294967295 := by
  sorry

end OMA.S_oeis_a250405
