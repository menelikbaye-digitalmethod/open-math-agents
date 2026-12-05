import Mathlib

/-!
# OEIS A305677: subsets whose product has the same squarefree part as n

Source: https://oeis.org/A305677
Credit: Sudharsan Rajendiran

A305677(n) (n ≥ 1) is the number of subsets of `{n+1, n+2, ..., A072905(n)-1}` whose product
has the same squarefree part as n, where A072905(n) is the least k > n such that k*n is a
square. The entry conjectures that a(n) > 0 for all n ≥ 1.

Conventions: subsets are Finsets of `Finset.Ioo n (A072905 n)` (the empty product is 1). For
positive integers u and v, u and v have the same squarefree part if and only if u*v is a
perfect square, so the condition is stated as `IsSquare (n * ∏ S)`.
-/

namespace OMA.S_oeis_a305677

/-- A072905(n): the least k > n such that k*n is a square. -/
noncomputable def A072905 (n : ℕ) : ℕ := sInf {k : ℕ | n < k ∧ IsSquare (k * n)}

/-- A305677(n): the number of subsets of `{n+1, ..., A072905(n)-1}` whose product has the same
squarefree part as n. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ioo n (A072905 n)).powerset.filter (fun S => IsSquare (n * ∏ i ∈ S, i))).card

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a305677
