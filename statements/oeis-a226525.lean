import Mathlib

/-!
# A226525: Fortunate semiprimes: least m > 1 such that m + sp(n)# is semiprime, where sp# denotes the product of the semiprimes <= sp.

Source: https://oeis.org/A226525
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A226525 (Sean A. Irvine, Jonathan Vos Post and Robert
G. Wilson v, Jun 09 2013), second comment: Just like the Fortunate primes (A005235) we conjecture
that all terms are prime!

Conventions:
* The sequence has offset 1 (data 2, 2, 2, 5, 2, 3, 2, 7, 3, 19, 11, 3, ...).
* sp(k) is the k-th semiprime (a number with exactly two prime factors counted with multiplicity,
  `ArithmeticFunction.cardFactors m = 2`), `Nat.nth` of this predicate at k - 1; sp(n)# is the
  product of the first n semiprimes (helper `spr`). a(n) is the least m > 1 with m + sp(n)# a
  semiprime; the conjecture is stated for every least such m (`IsLeast`), for n >= 1 (the offset).
-/

namespace OMA.S_oeis_a226525

/-- The product of the first n semiprimes (A112141). -/
noncomputable def spr (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, Nat.nth (fun m => ArithmeticFunction.cardFactors m = 2) k

/-- The conjecture recorded in A226525. -/
theorem main : ∀ n m : ℕ, 1 ≤ n →
    IsLeast {j : ℕ | 1 < j ∧ ArithmeticFunction.cardFactors (j + spr n) = 2} m → m.Prime := by
  sorry

end OMA.S_oeis_a226525
