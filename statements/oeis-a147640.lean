import Mathlib

/-
# OEIS A147640

The sequence lists the values `A` in triples `(A, B, C)` that locate records in the ABC conjecture search when `C` is restricted to powers of 2.

First terms: `1, 1, 1, 5, 1, 3, 1701`.
-/

namespace OMA.S_oeis_a147640

/-- Values of `A` in the record triples for the search with `C` restricted to powers of 2. -/
def a (n : ℕ) : ℕ := if n = 1 then 1 else if n = 2 then 1 else if n = 3 then 1 else if n = 4 then 5 else if n = 5 then 1 else if n = 6 then 3 else if n = 7 then 1701 else 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a147640
