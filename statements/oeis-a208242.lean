import Mathlib

/-!
# OEIS A208242: perfect powers that are Brazilian repunits with at least three digits

Source: https://oeis.org/A208242
Credit: Sudharsan Rajendiran

A208242 lists the perfect powers `y^q` (`y > 1`, `q > 1`) which are repunits with three or more
digits in some base: `121 = 11111_3`, `343 = 111_18`, `400 = 1111_7`. These are the only known
solutions of the Nagell-Ljunggren equation `(b^m - 1)/(b - 1) = y^q` with `y > 1`, `q > 1`, `b > 1`,
`m > 2`. Bugeaud and Mignotte propose the conjecture (A) that the equation has only these three
solutions (their weaker alternative (B), finiteness of the set of solutions, follows from (A)).
We state conjecture (A): every solution has `y^q ∈ {121, 343, 400}`.

Conventions: `(b^m - 1)/(b - 1)` is written as the repunit `Sum_{i < m} b^i` (equal for `b > 1`,
and avoids division).
-/

namespace OMA.S_oeis_a208242

/-- The base-`b` repunit with `m` digits: `Sum_{i < m} b^i = (b^m - 1)/(b - 1)`. -/
def repunit (b m : ℕ) : ℕ := ∑ i ∈ Finset.range m, b ^ i

theorem main :
    ∀ b m y q : ℕ, 1 < b → 2 < m → 1 < y → 1 < q → repunit b m = y ^ q →
      y ^ q ∈ ({121, 343, 400} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a208242
