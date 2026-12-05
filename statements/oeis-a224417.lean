import Mathlib

/-!
# A224417: Least prime p such that sum_{k=0}^n B_k*x^{n-k} is irreducible modulo p, where B_k refers to the Bell number A000110(k).

Source: https://oeis.org/A224417
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A224417 (Zhi-Wei Sun, Apr 06 2013): Conjecture: a(n) <
4n^2-1 for all n>0.

Conventions:
* The sequence has offset 1 (data 2, 3, 2, 11, 3, 2, 193, 113, 2, 29, 71, 167, ...).
* `Irreducible modulo q` is `Irreducible` of the polynomial with coefficients in the field `ZMod
  q`.
* a(n) is the least prime q such that the polynomial is irreducible modulo q, so the bound on a(n)
  says that the polynomial is irreducible modulo some prime q satisfying the bound; this is what
  is stated.
* B_k is the Bell number `Nat.bell k`. The bound q < 4n^2 - 1 is written as q + 1 < 4n^2.
-/

namespace OMA.S_oeis_a224417

/-- The conjecture recorded in A224417. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ q : ℕ, q.Prime ∧ q + 1 < 4 * n ^ 2 ∧
    Irreducible (∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((Nat.bell k : ℕ) : ZMod q) * Polynomial.X ^ (n - k)) := by
  sorry

end OMA.S_oeis_a224417
