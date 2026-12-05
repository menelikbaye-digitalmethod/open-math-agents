import Mathlib

/-!
# OEIS A399995: numbers that never occur

Source: https://oeis.org/A399995

Credit: @max-otc

Claim: in A399995, the values 5 and 9 never occur as terms (the site's conjecture says many numbers, beginning with 5 and 9, never occur).
Conventions: offset 1, a(1) = 0; for n > 1, a(n) counts unordered pairs of positions i < j in 1..n-1 with a(i) + a(j) = a(n-1) (position n-1 itself is allowed).
Not stated here: the vague 'many numbers' beyond 5 and 9.
-/

namespace OMA.S_oeis_a399995

/-- Number of pairs of distinct positions i < j in the list whose entries sum to the last entry. -/
def next (l : List ℕ) : ℕ :=
  ((Finset.range l.length ×ˢ Finset.range l.length).filter
    (fun p => p.1 < p.2 ∧ l.getD p.1 0 + l.getD p.2 0 = l.getLast?.getD 0)).card

/-- The list [a(1), ..., a(k+1)]. -/
def lists : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => lists k ++ [next (lists k)]

/-- A399995 with offset 1. -/
def a (n : ℕ) : ℕ := (lists (n - 1)).getD (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 5 ∧ a n ≠ 9 := by
  sorry

end OMA.S_oeis_a399995
