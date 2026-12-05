import Mathlib

namespace OMA.S_oeis_a322469

/-- Fischer's row routine at a current entry x. Each successful division
appends x and x/3 before continuing at 2(x/3). -/
def run (x : ℕ) : List ℕ :=
  if 0 < x ∧ 3 ∣ x then x :: (x/3) :: run (2*(x/3)) else [x]
termination_by x
decreasing_by omega

/-- The original row numbered i+1. -/
def row (i : ℕ) : List ℕ := run (4*i+3)

/-- The first n rows concatenated in their original order. -/
def rows : ℕ → List ℕ
  | 0 => []
  | n+1 => rows n ++ row n

/-- One-based indexing. The first j nonempty rows include the jth entry. -/
def a (j : ℕ) : ℕ := ((rows j)[j-1]?).getD 0

/-- Oliveira's explicit formula for Fischer's companion sequence A338186. -/
def pos (k : ℕ) : ℕ := (3^(2*k+1)+4*k+1)/2

theorem main : ∀ k : ℕ, a (pos k)=4^k ∧
    (∀ j : ℕ, pos k ≤ j → j < pos (k+1) → a (pos k) ≤ a j) ∧
    (∀ j : ℕ, pos k ≤ j → 4^k ≤ a j) := by
  sorry

end OMA.S_oeis_a322469
