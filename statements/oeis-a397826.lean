import Mathlib

/-!
# OEIS A397826: greedy coprime-neighbor numbers on a hexagon spiral, starting with 2

Source: https://oeis.org/A397826
Credit: Sudharsan Rajendiran

A397826: `a(1) = 2`; for `n > 1`, `a(n)` is the smallest unused number greater than 2, placed on a
hexagon spiral, that is coprime to every earlier term adjacent to it on the spiral (the entry's
example: a(10) = 8 is the smallest unused number coprime to all of its earlier neighbors 3, 5, 17).
The entry conjectures that the sequence contains all positive numbers. Since `1` can never occur
(every term after the first exceeds 2), we state the conjecture for the numbers `m ≥ 2`: every
`m ≥ 2` is a term. This added hypothesis `m ≥ 2` only excludes the trivial counterexample `1`.

Conventions: cells are axial coordinates `(q, r) : ℤ × ℤ` with the six unit steps
`E = (1, 0)`, `NE = (0, 1)`, `NW = (-1, 1)`, `W = (-1, 0)`, `SW = (0, -1)`, `SE = (1, -1)`; two cells
are adjacent iff their difference is one of these steps. The spiral (matching the illustration in
the entry) puts the first term at the origin and the second at `E`, then runs counterclockwise:
after ring `k - 1` it steps `E` once and traces ring `k` by the steps
`NE^(k-1), NW^k, W^k, SW^k, SE^k, E^k`. Internally terms are indexed from `0`, so `b i = a(i + 1)`.
-/

namespace OMA.S_oeis_a397826

/-- The steps of ring `k ≥ 1` of the spiral, followed by the step `E` into ring `k + 1`. -/
def ringMoves (k : ℕ) : List (ℤ × ℤ) :=
  List.replicate (k - 1) (0, 1) ++ List.replicate k (-1, 1) ++ List.replicate k (-1, 0) ++
    List.replicate k (0, -1) ++ List.replicate k (1, -1) ++ List.replicate k (1, 0) ++ [(1, 0)]

/-- All spiral steps from the center through ring `K` (the step from cell `n` to cell `n + 1` is
entry `n`; this list has more than `K` entries). -/
def moves (K : ℕ) : List (ℤ × ℤ) :=
  (1, 0) :: (List.range K).flatMap (fun k => ringMoves (k + 1))

/-- The cell of the `n`-th term of the spiral (0-based; the first term at the origin). -/
def pos (n : ℕ) : ℤ × ℤ :=
  ((moves n).take n).sum

/-- Two cells of the hexagonal grid are adjacent. -/
def Adj (c d : ℤ × ℤ) : Prop :=
  (d.1 - c.1, d.2 - c.2) ∈
    ([(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] : List (ℤ × ℤ))

/-- The first `n` terms, 0-based: the first is `2`; each later term is the least unused `m > 2`
coprime to every earlier term in an adjacent cell. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    tab n ++ [if n = 0 then 2 else
      sInf {m : ℕ | 2 < m ∧ m ∉ tab n ∧
        ∀ j < n, Adj (pos j) (pos n) → Nat.Coprime m ((tab n).getD j 0)}]

/-- `b i = A397826(i + 1)`. -/
noncomputable def b (i : ℕ) : ℕ :=
  (tab (i + 1)).getD i 0

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ i : ℕ, b i = m := by
  sorry

end OMA.S_oeis_a397826
