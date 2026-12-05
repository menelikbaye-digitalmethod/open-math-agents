import Mathlib

/-!
# Non-adjacent permutations of an N by N table

Source: https://mathoverflow.net/questions/463479
Credit: Sudharsan Rajendiran

Cells of an `N × M` table are pairs `(a, b)` (row, column). An ordered pair of cells `(x, y)`,
`x = (a, b)`, `y = (c, d)`, is horizontally adjacent if `c = a` and `d = b + 1`, and vertically
adjacent if `c = a + 1` and `d = b`. A permutation `π` of the `N M` cells is non-adjacent if there is
no ordered pair `(x, y)` such that both `(x, y)` and `(π x, π y)` are horizontally adjacent, and no
ordered pair such that both are vertically adjacent. `f(N, M)` is the probability that a uniformly
random permutation of the cells is non-adjacent.

The asker (Bill Bradley, 2024) reports Monte Carlo estimates of `f(N, N)` suggesting that it
converges to `e^(-2)`; the only answer gives a heuristic inclusion-exclusion argument (for the torus
version) supporting this value. We state the conjectured limit `f(N, N) → e^(-2)` as `N → ∞`.

Conventions: cells are `Fin N × Fin M` with 0-indexed rows and columns; `f N M` is the number of
non-adjacent permutations divided by `(N M)!`, as a real number.
-/

namespace OMA.S_mo_463479

/-- `(x, y)` is horizontally adjacent: same row, and the column of `y` is one more than that of `x`. -/
def HAdj {N M : ℕ} (x y : Fin N × Fin M) : Prop :=
  y.1 = x.1 ∧ y.2.val = x.2.val + 1

/-- `(x, y)` is vertically adjacent: same column, and the row of `y` is one more than that of `x`. -/
def VAdj {N M : ℕ} (x y : Fin N × Fin M) : Prop :=
  y.1.val = x.1.val + 1 ∧ y.2 = x.2

/-- `π` is non-adjacent: it maps no horizontally adjacent pair to a horizontally adjacent pair and
no vertically adjacent pair to a vertically adjacent pair. -/
def NonAdj {N M : ℕ} (π : Equiv.Perm (Fin N × Fin M)) : Prop :=
  ¬ ∃ x y, (HAdj x y ∧ HAdj (π x) (π y)) ∨ (VAdj x y ∧ VAdj (π x) (π y))

open Classical in
/-- `f(N, M)`: the probability that a uniformly random permutation of the cells is non-adjacent. -/
noncomputable def f (N M : ℕ) : ℝ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin N × Fin M))).filter NonAdj).card / ((N * M).factorial : ℝ)

open Filter Topology in
theorem main :
    Tendsto (fun N : ℕ => f N N) atTop (𝓝 (Real.exp (-2))) := by
  sorry

end OMA.S_mo_463479
