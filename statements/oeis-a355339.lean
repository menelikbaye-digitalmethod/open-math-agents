import Mathlib.Algebra.Ring.Parity

/-!
# Central even entries of the knight-walk triangle

Rémy Sigrist's OEIS A355339 conjectures that the central run of even entries
in row `n` of A355320 has length one exactly at the positive numbers of
the form `2^r - 2` (A000918). The columns are indexed about zero. A run has
length one precisely when the center is even and both its immediate neighbors
are odd. At row zero the center is one, as required by the offset convention.

Sources: https://oeis.org/A355339, https://oeis.org/A355320,
https://oeis.org/A000918.
-/

namespace OMA.S_oeis_a355339

/-- Number of upward knight walks to column `k` of row `n`, starting at (0,0). -/
def row : ℕ → ℤ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = -2 ∨ k = 2 then 1 else 0
  | n + 2, k => row (n + 1) (k - 2) + row (n + 1) (k + 2) +
      row n (k - 1) + row n (k + 1)

theorem main : ∀ n : ℕ,
    (Even (row n 0) ∧ Odd (row n (-1)) ∧ Odd (row n 1)) ↔
      0 < n ∧ ∃ r : ℕ, n + 2 = 2 ^ r := by
  sorry

end OMA.S_oeis_a355339
