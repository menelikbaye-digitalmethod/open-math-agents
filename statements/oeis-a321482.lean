import Mathlib

/-!
# OEIS A321482: a(n) = log_2(A305677(n))

Source: https://oeis.org/A321482
Credit: Sudharsan Rajendiran

A321482(n) = log_2(A305677(n)), where A305677(n) is the number of subsets of
`{n+1, n+2, ..., A072905(n)-1}` whose product has the same squarefree part as `n`, and A072905(n) is
the least `k > n` such that `k * n` is a perfect square. The sequence is well defined only if
A305677(n) is positive; it is conjectured that A305677(n) > 0 for all n >= 1 (with the convention
a(n) = -1 otherwise). We state this conjecture.

Conventions: for positive integers, a product `P` has the same squarefree part as `n` exactly when
`n * P` is a perfect square, which is how we encode it. The empty subset (product 1) is included.
A072905 is defined as `sInf` of the set of `k > n` with `k * n` a square (this set is nonempty).
-/

namespace OMA.S_oeis_a321482

/-- A072905(n): the least `k > n` such that `k * n` is a perfect square. -/
noncomputable def a072905 (n : ℕ) : ℕ :=
  sInf {k : ℕ | n < k ∧ IsSquare (k * n)}

/-- A305677(n): the number of subsets of `{n+1, ..., A072905(n)-1}` whose product has the same
squarefree part as `n`, i.e. whose product times `n` is a perfect square. -/
noncomputable def a305677 (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioo n (a072905 n)).powerset.filter
    (fun S => IsSquare (n * ∏ i ∈ S, i))).card

/-- The conjecture behind A321482: A305677(n) > 0 for every n >= 1, so that
A321482(n) = log_2(A305677(n)) is always defined. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a305677 n := by
  sorry

end OMA.S_oeis_a321482
