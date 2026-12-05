import Mathlib

/-!
# OEIS A036496: lines through a triangular-lattice spiral and minimal polyhex perimeters

Source: https://oeis.org/A036496
`a(n)` is the number of lines that intersect the first `n` points on a spiral on a triangular
lattice; the spiral starts at `(0,0)`, goes to `(1,0)` and `(1/2, √3/2)` and continues
counterclockwise (offset 0; terms 0, 3, 5, 6, 7, 8, 9, 9, 10, 11, 11, 12, ...).
Conjecture (Winston C. Yang, Apr 06 2002): `a(n)` is half the minimal perimeter of a polyhex of
`n` hexagons. (Sascha Kurz, Mar 17 2008: this follows from Brunvoll, Cyvin and Cyvin, 1993.)

Conventions. The lattice point `x • (1,0) + y • (1/2, √3/2)` is written `(x, y) : ℤ × ℤ`; its six
neighbours are `(x, y) + d` for `d ∈ hexDirs`. The lines are those of the lattice: horizontal
(`y` constant) and at 60 and 120 degrees (`x` constant, `x + y` constant), as in the entry's
example for `n = 3` (2 + 2 + 2 lines); so `a n` adds the numbers of distinct values of `y`, of `x`
and of `x + y` over the first `n` spiral points. `spiral i` is the `i`-th point, 0-based. Ring
`k ≥ 1` is made of the `6k` points with indices `3k(k-1)+1, ..., 3k(k+1)`: it starts at
`(k, 1-k)`, next to the last point `(k-1, 1-k)` of the previous ring, goes up to the corner `(k,0)`
and then once around counterclockwise through the corners `(0,k)`, `(-k,k)`, `(-k,0)`, `(0,-k)`,
`(k,-k)`; ring 1 is `(1,0)`, `(0,1)`, `(-1,1)`, `(-1,0)`, `(0,-1)`, `(1,-1)`. This reproduces every
listed term (n = 0..71), and `⌈√(12n-3)⌉` (the entry's formula) for `1 ≤ n ≤ 200` and at
`n = 500, 777, 1000`.
Hexagon centres of the hexagonal tiling form this triangular lattice, and two hexagons share an
edge exactly when their centres are neighbours. So a polyhex of `n` hexagons is a set `S` of `n`
lattice points whose neighbour graph is connected, and its perimeter (number of boundary edges) is
the number of pairs `(c, d)` with `c ∈ S`, `d ∈ hexDirs`, `c + d ∉ S`, since each edge of a hexagon
is shared with exactly one neighbouring cell. Holes are allowed; their edges are boundary edges.
There is no polyhex with 0 hexagons, so the conjecture is read for `n ≥ 1`; "a(n) is half the
minimal perimeter" is `IsLeast (perimeters of n-hexagon polyhexes) (2 * a n)`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a036496

/-- The six neighbour offsets of the triangular lattice, in the coordinates above. -/
def hexDirs : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

/-- Neighbouring lattice points, equivalently hexagons sharing an edge. -/
def hexGraph : SimpleGraph (ℤ × ℤ) := SimpleGraph.circulantGraph (hexDirs : Set (ℤ × ℤ))

/-- Number of boundary edges of the polyhex with cells `S`. -/
def perimeter (S : Finset (ℤ × ℤ)) : ℕ :=
  ((S ×ˢ hexDirs).filter (fun cd => cd.1 + cd.2 ∉ S)).card

/-- The ring of the spiral containing point `i ≥ 1`: the `k` with `3k(k-1) < i ≤ 3k(k+1)`. -/
def ring (i : ℕ) : ℕ := ((Finset.Icc 1 i).filter (fun k => 3 * k * (k - 1) < i)).card

/-- The `i`-th point (0-based) of the counterclockwise spiral on the triangular lattice. -/
def spiral (i : ℕ) : ℤ × ℤ :=
  if i = 0 then (0, 0) else
    let k : ℤ := ring i
    let j : ℤ := (i : ℤ) - 3 * k * (k - 1) - 1
    let u : ℤ := j - (k - 1)
    if j ≤ k - 1 then (k, 1 - k + j)
    else if u ≤ k then (k - u, u)
    else if u ≤ 2 * k then (k - u, k)
    else if u ≤ 3 * k then (-k, 3 * k - u)
    else if u ≤ 4 * k then (u - 4 * k, 3 * k - u)
    else (u - 4 * k, -k)

/-- A036496: the number of lattice lines meeting the first `n` points of the spiral. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range n).image (fun i => (spiral i).2)).card +
    ((Finset.range n).image (fun i => (spiral i).1)).card +
    ((Finset.range n).image (fun i => (spiral i).1 + (spiral i).2)).card

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      IsLeast {p : ℕ | ∃ S : Finset (ℤ × ℤ), S.card = n ∧
        (hexGraph.induce (S : Set (ℤ × ℤ))).Connected ∧ perimeter S = p} (2 * a n) := by
  sorry

end OMA.S_oeis_a036496
