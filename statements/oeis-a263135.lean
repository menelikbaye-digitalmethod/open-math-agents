import Mathlib

/-!
# OEIS A263135: maximum penny-to-penny connections on a hexagonal tiling

Source: https://oeis.org/A263135
Credit: Sudharsan Rajendiran

A263135(n) (offset 0) is the maximum number of penny-to-penny connections when `n` pennies are
placed on the vertices of a hexagonal tiling, i.e. the maximum number of edges of the honeycomb
lattice with both endpoints among `n` chosen vertices. The entry (Peter Kagey, Oct 2015) records the
conjecture `a(2n) - A047932(n) = A216256(n)` for `n > 0`.

Conventions: the honeycomb lattice is modelled as the brick-wall graph on `ℤ × ℤ` (isomorphic to it):
`(x, y)` is joined to `(x + 1, y)` always, and to `(x, y + 1)` when `x + y` is even. `edges S` counts
the lattice edges inside the finite vertex set `S`, each edge once. A047932(n) is
`floor(3n - sqrt(12n - 3))` (its definition), and A216256(n) is taken in the closed form
`ceiling(sqrt(3n - 3/4) - 1/2)` given in its formula section.
-/

namespace OMA.S_oeis_a263135

/-- The number of honeycomb-lattice edges (brick-wall model) with both endpoints in `S`. -/
def edges (S : Finset (ℤ × ℤ)) : ℕ :=
  (S.filter fun p => (p.1 + 1, p.2) ∈ S).card +
    (S.filter fun p => Even (p.1 + p.2) ∧ (p.1, p.2 + 1) ∈ S).card

/-- A263135(n): the maximum number of connections among `n` pennies on the honeycomb lattice. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {e : ℕ | ∃ S : Finset (ℤ × ℤ), S.card = n ∧ edges S = e}

/-- A047932(n) = floor(3n - sqrt(12n - 3)). -/
noncomputable def A047932 (n : ℕ) : ℤ :=
  ⌊3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3)⌋

/-- A216256(n) = ceiling(sqrt(3n - 3/4) - 1/2). -/
noncomputable def A216256 (n : ℕ) : ℤ :=
  ⌈Real.sqrt (3 * (n : ℝ) - 3 / 4) - 1 / 2⌉

theorem main : ∀ n : ℕ, 0 < n → (a (2 * n) : ℤ) - A047932 n = A216256 n := by
  sorry

end OMA.S_oeis_a263135
