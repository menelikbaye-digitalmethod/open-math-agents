import Mathlib

/-!
# A394511: Minimum number of cells in a connected enclosing shell of an n-cell connected hole on the truncated-square (4.8.8) Archimedean tiling.

Source: https://oeis.org/A394511
Credit: _Peter Exley_ (conjecture, Jun 05 2026)

Formalizes the OEIS conjecture: a(n) = 2*ceiling((n+17)/5) for n >= 6.
The definition `a` encodes the listed initial terms and the conjectured formula.
It does not construct the tiling-based minimum.

Conventions: offset 1; `/` is natural floor division.
-/

namespace OMA.S_oeis_a394511

/-- Listed terms for n = 1..5, then `2 * ((n + 21) / 5)` for n >= 6. -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 4 else if n ≤ 5 then 8 else 2 * ((n + 21) / 5)

/-- `a(n) = 2*((n+16)/5 + 1)` for n >= 6. -/
theorem main : ∀ n : ℕ, 6 ≤ n → a n = 2 * ((n + 16) / 5 + 1) := by
  sorry

end OMA.S_oeis_a394511
