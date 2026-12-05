import Mathlib

/-!
# A357061: Number of edges in a square when n internal squares are drawn between the 4n points that divide each side into n+1 equal parts.

Source: https://oeis.org/A357061

Conjecture: a(n) = 8*n^2 + 4 for squares that only contain simple intersections when cut by n internal squares. This is never the case for odd n >= 5.

Conventions: offset 0. `a` is the 42 known OEIS terms (n = 0..41). The geometric rule is not formalized.
-/

namespace OMA.S_oeis_a357061

/-- Terms a(0..41) from the OEIS data; 0 beyond the table. -/
def a (n : ℕ) : ℕ :=
  [4,12,36,76,132,180,292,348,516,604,804,892,1156,1284,1572,1708,2052,2180,2596,2796,3204,3412,3876,4012,4612,4860,5412,5668,6276,6508,7204,7460,8172,8524,9252,9516,10372,10740,11532,11900,12804,13100].getD n 0

/-- For odd n >= 5, a(n) differs from 8n^2 + 4. -/
theorem main : ∀ n : ℕ, Odd n → 5 ≤ n → a n ≠ 8 * n ^ 2 + 4 := by
  sorry

end OMA.S_oeis_a357061
