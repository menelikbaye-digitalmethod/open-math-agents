import Mathlib

open scoped BigOperators

namespace OMA.S_mo_75176

/-- The terminating hypergeometric value
`₃F₂(-m, -n, 1/2; 1, 1; 4)`, written in its positive finite-sum form
`∑_{k=0}^{min m n} C(m,k) C(n,k) C(2k,k)`. -/
def hyper3F2 (m n : ℕ) : ℕ :=
  (Finset.range (min m n + 1)).sum
    (fun k => Nat.choose m k * Nat.choose n k * Nat.choose (2 * k) k)

/-- For `m,n ≥ 1`, the terminating hypergeometric value satisfies the
nontrivial upper bound `₃F₂(-m,-n,1/2;1,1;4) ≤ 3^(m+n)`. -/
theorem main : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → hyper3F2 m n ≤ 3 ^ (m + n) := by
  sorry

end OMA.S_mo_75176
