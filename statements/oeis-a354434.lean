import Mathlib

/-!
# A354434 is a permutation of the positive integers

Source: https://oeis.org/A354434
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Place numbers on the square spiral: `a(1) = 1` at the centre; for `n > 1`, `a(n)` is the smallest
unused positive integer sharing a factor with every number already placed in the Moore
neighbourhood of the `n`-th cell. Conjecture: the sequence is a permutation of the positive
integers. Terms are distinct by construction, so `main` states that every positive integer
occurs.

Conventions:
* Cells of the spiral: cell 0 is `(0,0)`; the spiral walks legs of lengths `1,1,2,2,3,3,…` in
  the directions right, up, left, down, cyclically (`2` right of `1`, `4` above `2`, as in the
  OEIS picture). `cell k` is the position of `a(k+1)`.
* Moore neighbourhood: the 8 cells at Chebyshev distance 1. Neighbours equal to `1` impose no
  condition (with that reading `a(2) = 2`, as in the data); "shares a factor" means `gcd > 1`.
-/

namespace OMA.S_oeis_a354434

/-- Direction of leg `j`: right, up, left, down. -/
def dir (j : ℕ) : ℤ × ℤ :=
  match j % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

/-- The leg containing step `k` (legs have lengths `1,1,2,2,3,3,…`). -/
def legOf (k : ℕ) : ℕ :=
  ((List.range (2 * k + 2)).flatMap fun j => List.replicate (j / 2 + 1) j).getD k 0

/-- Position of cell `k` of the square spiral. -/
def cell : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 => cell k + dir (legOf k)

/-- Moore adjacency. -/
def Adj (p q : ℤ × ℤ) : Prop :=
  p ≠ q ∧ |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1

/-- The next term after the list `L` of terms already placed. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ L ∧
    ∀ i < L.length, Adj (cell i) (cell L.length) → L.getD i 0 ≠ 1 → 1 < Nat.gcd m (L.getD i 0)}

/-- The first `n` terms. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++ [next (terms n)]

/-- `a(n)` for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a354434
