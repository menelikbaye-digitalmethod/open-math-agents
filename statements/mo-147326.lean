import Mathlib

/-!
# Unique domino tiling

Source: https://mathoverflow.net/questions/147326
Credit: @zarnab222-dev

The source's motivating example asserts: for n >= 1 there is a bijection between the Young
diagrams of 2n which have a unique tiling by dominos and two copies of the set of partitions
of n. Since both sets are finite, this says that the number of partitions of 2n whose Young
diagram has exactly one domino tiling equals 2 p(n). This states that equality for
1 <= n <= 10. Conventions: partitions are weakly decreasing lists of positive parts; the Young
diagram of t is the set of cells (i, j) with j < t_i, listed in row-major order; `tilings`
counts domino tilings (perfect matchings of the cells under horizontal and vertical unit
adjacency) by the standard recursion: the first remaining cell in row-major order is covered
either by a horizontal domino with its right neighbour or by a vertical one with the cell below.
-/

namespace OMA.S_mo_147326

/-- Partitions of `n` with all parts at most `m`, as weakly decreasing lists; `f` is fuel. -/
def partsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m =>
    if n = 0 then [[]] else
      (List.range (min m n)).flatMap
        (fun k => (partsAux f (n - (k + 1)) (k + 1)).map (fun t => (k + 1) :: t))

/-- All partitions of `n`, as weakly decreasing lists of positive parts. -/
def partitions (n : ℕ) : List (List ℕ) := partsAux n n n

/-- Cells of the Young diagram of `t`, in row-major order. -/
def cells (t : List ℕ) : List (ℕ × ℕ) :=
  (List.range t.length).flatMap (fun i => (List.range (t.getD i 0)).map (fun j => (i, j)))

/-- Number of domino tilings of a region given as a row-major sorted list of cells (fuel `f`). -/
def tilingsAux : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 1
  | 0, _ :: _ => 0
  | f + 1, (i, j) :: rest =>
    (if (i, j + 1) ∈ rest then tilingsAux f (rest.erase (i, j + 1)) else 0) +
    (if (i + 1, j) ∈ rest then tilingsAux f (rest.erase (i + 1, j)) else 0)

/-- Number of domino tilings of the Young diagram of `t`. -/
def tilings (t : List ℕ) : ℕ := tilingsAux t.sum (cells t)

theorem main : ∀ n ∈ Finset.Icc 1 10,
    ((partitions (2 * n)).filter (fun t => tilings t = 1)).length = 2 * (partitions n).length := by
  sorry

end OMA.S_mo_147326
