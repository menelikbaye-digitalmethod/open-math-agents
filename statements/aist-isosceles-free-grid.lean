import Mathlib

/-!
# Largest isosceles-free subsets of the n×n grid: is C(n) ≥ c·n?

Source: https://arxiv.org/abs/2610.04194 (Song, 2026); question collected by Marcello
Pichini's AI Science Tracker.

The problem, as stated in the catalogue: let `C(n)` be the largest size of a set
`S ⊆ {1, …, n}²` containing no three points that form an isosceles triangle, degenerate
ones included (so `S` has no three equally spaced collinear points). Each row of `S` is
then free of 3-term arithmetic progressions, so `C(n) = o(n²)`. Known:
`C(n) = Ω(n · √(log log n / log n))` (Song, arXiv:2610.04194, 2026, improving the bound
from PatternBoost); computer searches (PatternBoost, AlphaEvolve) found large examples.
Determine the order of growth of `C(n)`; in particular, is `C(n) ≥ c·n` for some constant
`c > 0`?

Conventions of this translation.
* `main` is the concrete question the catalogue singles out: is there a constant `c > 0`
  with `C(n) ≥ c·n`? It is stated for every `n ≥ 1`. This is equivalent to the eventual
  form (for all large `n`), since `C(n) ≥ 1` for `n ≥ 1` (a single point), so shrinking
  `c` covers the finitely many small `n`.
* Points are pairs of integers in `{1, …, n} × {1, …, n}`. Three distinct points `p q r`
  form an isosceles triangle when two of the sides from one of them are equal; with `p`
  as that apex this is `|pq| = |pr|`, compared through squared Euclidean distances, which
  are integers. Degenerate triangles are included automatically: three collinear points
  with `|pq| = |pr|` are exactly three equally spaced points with `p` in the middle.
  `IsoscelesFree S` says that no three distinct points of `S` do this, for any choice of
  apex. OEIS A271907 counts the variant that allows degenerate triangles
  (1, 2, 4, 6, 8, 10, 12, … for n = 1, …, 7); with them excluded from `S`, as here, an
  exhaustive search gives 1, 2, 4, 6, 7, 9, 10.
* `C n` is the supremum of the sizes of isosceles-free subsets of the grid. The set of
  sizes is nonempty (the empty set) and bounded by `n²`, so this is a maximum.
-/

namespace OMA.S_aist_isosceles_free_grid

/-- The `n × n` grid `{1, …, n} × {1, …, n}` of integer points. -/
noncomputable def grid (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n

/-- The squared Euclidean distance between two integer points. -/
def sqDist (p q : ℤ × ℤ) : ℤ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- No three distinct points of `S` form an isosceles triangle (degenerate ones included):
there is no apex `p` and two other points `q ≠ r` of `S` at the same distance from `p`. -/
def IsoscelesFree (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → sqDist p q ≠ sqDist p r

/-- `C(n)`: the largest size of an isosceles-free subset of the `n × n` grid. -/
noncomputable def C (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (ℤ × ℤ), S ⊆ grid n ∧ IsoscelesFree S ∧ S.card = k}

/-- The catalogue's question: is there a constant `c > 0` with `C(n) ≥ c·n` for all
`n ≥ 1`, i.e. do isosceles-free subsets of the `n × n` grid of linear size exist? -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ (C n : ℝ) := by
  sorry

end OMA.S_aist_isosceles_free_grid
