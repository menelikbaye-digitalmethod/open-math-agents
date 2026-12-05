import Mathlib

/-!
# A379460: Array read by downward antidiagonals: A(n,k) = A(n,k-1) + (k+1)*(A(n-1,k) + A(n-1,k+1)) with A(n,0) = A(n-1,0) + A(n-1,1), A(0,k) = 1, n >= 0, k >= 0.

Source: https://oeis.org/A379460
Credit: @kristianstoyl

The conjecture stated here, from the FORMULA section of the entry:

  Conjecture: A(n,0) = A006351(n+1).

Definitions and conventions.
* `A379460 n k` is the array of the title, for all n, k >= 0: A(0,k) = 1,
  A(n,0) = A(n-1,0) + A(n-1,1) and A(n,k) = A(n,k-1) + (k+1)*(A(n-1,k) + A(n-1,k+1)) for
  n, k >= 1. Checked against the DATA of the entry: the first 10 antidiagonals (55 terms)
  1; 1, 2; 1, 6, 8; 1, 12, 44, 52; 1, 20, 140, 420, 472; ... agree (antidiagonal s lists
  A(0,s), A(1,s-1), ..., A(s,0)).
* A006351 (number of series-parallel networks with n labeled edges, offset 1) is `a`. The
  OEIS entry A006351 gives its e.g.f. A(x) as the reversion of 2*log(1+x) - x, equivalently
  A(0) = 0 and A'(x) = (1 + A(x))/(1 - A(x)). Comparing coefficients in A'*(1 - A) = 1 + A gives
  a(1) = 1 and, for m >= 1,
    a(m+1) = a(m) + Sum_{k=1..m} C(m,k)*a(k)*a(m+1-k),
  which is the definition used here (with a(0) = 0 for the constant term); it is the same
  definition as in the merged statement of A006351 in this repository. Checked against the DATA
  of A006351: a(1..10) = 1, 2, 8, 52, 472, 5504, 78416, 1320064, 25637824, 564275648.
* The conjecture is stated for every n >= 0, the full range of the array.
-/

namespace OMA.S_oeis_a379460

/-- A006351, by the coefficient recurrence of `A'(1 - A) = 1 + A`, with `a 0 = 0`, `a 1 = 1`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) => a (n + 1) +
      ∑ k : Fin (n + 1), (n + 1).choose (k.val + 1) * a (k.val + 1) * a (n + 1 - k.val)

/-- The array A379460. -/
def A379460 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, 0 => A379460 n 0 + A379460 n 1
  | n + 1, k + 1 => A379460 (n + 1) k + (k + 2) * (A379460 n (k + 1) + A379460 n (k + 2))

/-- Conjecture: `A(n,0) = A006351(n+1)` for all `n >= 0`. -/
theorem main : ∀ n : ℕ, A379460 n 0 = a (n + 1) := by
  sorry

end OMA.S_oeis_a379460
