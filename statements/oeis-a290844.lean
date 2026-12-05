import Mathlib

/-!
# A290844: Square array read by antidiagonals downwards: A(n, k) = (Sum_{i=1..n} i^k) - (n+1)^k for n >= 1, k >= 1.

Source: https://oeis.org/A290844
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A290844 (Felix Fröhlich, Aug 12 2017): Paul Erdős
conjectured that A(n, k) = 0 only for (n, k) = (2, 1).

Conventions:
* The sequence has offset 1 (data -1, -3, 0, -7, -4, 2, -15, -18, -2, 5, -31, -64, ...).
* A(n, k) = (Sum_(i=1..n) i^k) - (n+1)^k for n, k >= 1; A(n, k) = 0 is the equation Sum_(i=1..n)
  i^k = (n+1)^k (sum over `Finset.Icc 1 n`). That (2, 1) is a solution is a finite check, not part
  of the statement.
-/

namespace OMA.S_oeis_a290844

/-- The conjecture recorded in A290844. -/
theorem main : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∑ i ∈ Finset.Icc 1 n, i ^ k = (n + 1) ^ k → n = 2 ∧
    k = 1 := by
  sorry

end OMA.S_oeis_a290844
