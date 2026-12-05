import Mathlib

namespace OMA.S_mo_44524

/-- An axis-parallel integer square `(x, y, s)`: lower-left corner `(x, y)`, side `s`. It covers the
unit cell with lower-left corner `(i, j)` when `x ≤ i < x + s` and `y ≤ j < y + s`. -/
def Covers (q : ℕ × ℕ × ℕ) (c : ℕ × ℕ) : Prop :=
  q.1 ≤ c.1 ∧ c.1 < q.1 + q.2.2 ∧ q.2.1 ≤ c.2 ∧ c.2 < q.2.1 + q.2.2

instance (q : ℕ × ℕ × ℕ) (c : ℕ × ℕ) : Decidable (Covers q c) := by
  unfold Covers; infer_instance

/-- `L` is a tiling of the `m × n` rectangle `[0, m] × [0, n]` by integer-sided squares: every square has
positive side and lies in the rectangle, and every unit cell of the rectangle is covered by exactly
one square of `L`. -/
def IsTiling (m n : ℕ) (L : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ q ∈ L, 0 < q.2.2 ∧ q.1 + q.2.2 ≤ m ∧ q.2.1 + q.2.2 ≤ n) ∧
    ∀ i < m, ∀ j < n, L.countP (fun q => decide (Covers q (i, j))) = 1

/-- The minimum number of integer-sided squares in a tiling of the `m × n` rectangle. -/
noncomputable def minSquares (m n : ℕ) : ℕ :=
  sInf {k | ∃ L, IsTiling m n L ∧ L.length = k}

/-- The number of squares used by the greedy (Euclidean-algorithm) tiling of the `m × n` rectangle:
cut off `⌊n / m⌋` squares of side `m` and recurse on the remaining `(n mod m) × m` rectangle. -/
def euclidCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => n / (m + 1) + euclidCount (n % (m + 1)) (m + 1)
termination_by m => m
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos m)

/-- MathOverflow 44524, "Minimum tiling of a rectangle by squares"
https://mathoverflow.net/questions/44524

The question asks for an efficient way to compute the minimum number of integer-sided squares tiling
an `n × m` rectangle; the comments propose the Euclidean algorithm (greedily cutting off the largest
square). `main` states that this greedy count is always the minimum. -/
theorem main : ∀ m n : ℕ, 0 < m → 0 < n → minSquares m n = euclidCount m n := by
  sorry

end OMA.S_mo_44524
