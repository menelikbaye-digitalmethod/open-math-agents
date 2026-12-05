import Mathlib

/-!
# A224418: Least prime q such that sum_{k=0}^n p(k)*x^{n-k} is irreducible modulo q, where p(k) refers to the partition number A000041(k).

Source: https://oeis.org/A224418
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A224418 (Zhi-Wei Sun, Apr 06 2013): Conjecture: a(n) <
n^2 for all n > 1.

Conventions:
* The sequence has offset 1 (data 2, 3, 2, 11, 2, 13, 19, 19, 13, 29, 73, 47, ...).
* `Irreducible modulo q` is `Irreducible` of the polynomial with coefficients in the field `ZMod
  q`.
* a(n) is the least prime q such that the polynomial is irreducible modulo q, so the bound on a(n)
  says that the polynomial is irreducible modulo some prime q satisfying the bound; this is what
  is stated.
* p(.) is the partition function A000041: p(z) is the cardinality of the Mathlib type
  `Nat.Partition z` (helper `p`).
-/

namespace OMA.S_oeis_a224418

/-- p(n), the number of partitions of n. -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- The conjecture recorded in A224418. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ q : ℕ, q.Prime ∧ q < n ^ 2 ∧
    Irreducible (∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((p k : ℕ) : ZMod q) * Polynomial.X ^ (n - k)) := by
  sorry

end OMA.S_oeis_a224418
