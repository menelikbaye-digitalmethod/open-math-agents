import Mathlib

/-!
# A317745: Square array T(n,k) (n >= 1, k >= 1) read by antidiagonals: first row and column are A085090, other entries equal sum of entries in first row and first column.

Source: https://oeis.org/A317745
Credit: @Aryan-Poonacha

Formalized claim (comment on the OEIS page): this is related to Goldbach's conjecture,
since entries for which the leftmost entry and the top entry are both nonzero are the
sums of two primes.

Definitions: A085090(n) = 2n-1 if 2n-1 is prime, otherwise 0; T(n,k) = A085090(n) +
A085090(k) (formula on the page). The leftmost entry of the row of T(n,k) is T(n,1) and
the top entry of its column is T(1,k). The remark about Goldbach's conjecture is context
and is not part of the claim.

Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.
-/

namespace OMA.S_oeis_a317745

/-- A085090: if 2n-1 is prime then a(n) = 2n-1, otherwise a(n) = 0. -/
def A085090 (n : ℕ) : ℕ := if (2 * n - 1).Prime then 2 * n - 1 else 0

/-- The array T(n,k) = A085090(n) + A085090(k). -/
def T (n k : ℕ) : ℕ := A085090 n + A085090 k

/-- Every entry T(n,k) whose leftmost entry T(n,1) and top entry T(1,k) are both nonzero
is a sum of two primes. -/
theorem main : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → T n 1 ≠ 0 → T 1 k ≠ 0 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ T n k = p + q := by
  sorry

end OMA.S_oeis_a317745
