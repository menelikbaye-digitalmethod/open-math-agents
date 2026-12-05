import Mathlib

open scoped BigOperators
open Matrix

namespace OMA.S_mo_396626

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

/-- Count all nonzero entries, with the two off-diagonal orientations counted separately. -/
def nonzeros {n : ℕ} (A : Square n) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n => A ij.1 ij.2 ≠ 0).card

/-- The trailing Schur complement after eliminating the first pivot. -/
def step {n : ℕ} (A : Square (n + 1)) : Square n :=
  Matrix.of fun i j =>
    A i.succ j.succ - (A i.succ 0 / A 0 0) * A 0 j.succ

/-- Scalar arithmetic for natural-order sparse LDLᵀ and one solve. The active degree counts
multipliers, pairs in one triangular Schur update, and terms in both triangular solves. -/
def operationsAt (degree : ℕ) : ℕ :=
  1 + 5 * degree + 2 * Nat.choose (degree + 1) 2

def work : (n : ℕ) → Square n → ℕ
  | 0, _ => 0
  | n + 1, A =>
    operationsAt ((Finset.univ.filter fun i : Fin n => A i.succ 0 ≠ 0).card) +
      work n (step A)

/-- Even the complete dimension and nonzero-count data can be identical in comparisons with
opposite arithmetic costs. The three systems are positive definite. -/
theorem main : ∃ (fast slow : Square 12) (small : Square 6),
    fast.PosDef ∧ slow.PosDef ∧ small.PosDef ∧
    nonzeros fast = 18 ∧ nonzeros slow = 18 ∧ nonzeros small = 18 ∧
    work 12 fast = 33 ∧ work 6 small = 52 ∧ work 12 slow = 62 := by
  sorry

end OMA.S_mo_396626
