import Mathlib

/-!
# A265436: least m such that the pairs from [m, n] can be ordered with monotonic sums and products

Source: https://oeis.org/A265436
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

OEIS: `a(n)` is the least `m` (`1 <= m <= n`) such that the set of pairs `(x, y)` of distinct terms
from `[m, n]` can be ordered in such a way that the corresponding sums `x + y` and products `x * y`
are monotonic. (OEIS comment: the pairs of distinct terms of `[m, n]` are first ordered according
to their sums, then by their products.)
Data: `a(1..20) = 1, 1, 1, 1, 2, 2, 3, 3, 4, 5, 6, 6, 7, 8, 8, 9, 10, 11, 12, 12`.

Such an ordering exists exactly when no two pairs are in conflict, i.e. when a strictly smaller
sum never comes with a strictly larger product; this is the definition `Orderable` below. Ties are
allowed (monotonic means non-decreasing): this is the reading that reproduces the OEIS data, for
instance `a(6) = 2` although `3 * 4 = 2 * 6` with `3 + 4 < 2 + 6`.

Conjecture (J.-F. Alcover, Dec 21 2015, derived from the assumed relationship with A035106): for
`n > 5`, if `sqrt(4n+1)` is an odd integer or `sqrt(n+1)` is an integer, then `a(n) = a(n-1)`,
otherwise `a(n) = a(n-1) + 1`.
(If `4n + 1` is a perfect square its root is automatically odd.)
-/

namespace OMA.S_oeis_a265436

/-- The pairs `x < y` of distinct terms of `[m, n]` can be ordered with monotonic sums and
products: whenever one pair has a strictly smaller sum than another, its product is not larger. -/
def Orderable (m n : ℕ) : Prop :=
  ∀ x y x' y' : ℕ, m ≤ x → x < y → y ≤ n → m ≤ x' → x' < y' → y' ≤ n →
    x + y < x' + y' → x * y ≤ x' * y'

/-- `a n`: the least `m` with `1 ≤ m ≤ n` such that `[m, n]` is orderable. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ Orderable m n}

theorem main :
    ∀ n : ℕ, 5 < n →
      ((IsSquare (4 * n + 1) ∨ IsSquare (n + 1)) → a n = a (n - 1)) ∧
      (¬ (IsSquare (4 * n + 1) ∨ IsSquare (n + 1)) → a n = a (n - 1) + 1) := by sorry

end OMA.S_oeis_a265436
