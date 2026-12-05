import Mathlib

/-!
# A386828: Least prime n < p <= 2*n^2 + 1 such that the polynomial Sum_{k=1..n} x^(n-k)/k^2 is irreducible modulo p, or 1 if such a prime p does not exist.

Source: https://oeis.org/A386828
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A386828 (Zhi-Wei Sun, Aug 05 2025): Conjecture: a(n) >
1 for all n > 1.

Conventions:
* The sequence has offset 1 (data 1, 3, 19, 13, 7, 17, 19, 13, 17, 13, 17, 31, ...).
* `Irreducible modulo q` is `Irreducible` of the polynomial with coefficients in the field `ZMod
  q`.
* For a prime p > n the numbers 1/k^2 (k = 1..n) are the inverses of k^2 in the field `ZMod p`.
* a(n) > 1 says that a prime p with n < p <= 2*n^2 + 1 exists such that the polynomial is
  irreducible modulo p; this is what is stated.
-/

namespace OMA.S_oeis_a386828

/-- The conjecture recorded in A386828. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n ^ 2 + 1 ∧
    Irreducible (∑ k ∈ Finset.Icc 1 n,
      Polynomial.C (((k : ZMod p) ^ 2)⁻¹) * Polynomial.X ^ (n - k)) := by
  sorry

end OMA.S_oeis_a386828
