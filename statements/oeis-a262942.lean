import Mathlib

/-!
# OEIS A262942: greedy permutation avoiding 3-term arithmetic progressions in equally spaced positions

Source: https://oeis.org/A262942
Credit: Sudharsan Rajendiran

A262942 is the sequence of positive integers where each term is chosen as small as possible
subject to the conditions that no three terms a(j), a(j+k), a(j+2*k) (for any j and k ≥ 1) form an
arithmetic progression (in any order) and that no term repeats. The entry conjectures that it is
a permutation of the natural numbers (positive integers). Since no term repeats by construction,
we state the remaining part: every positive integer occurs.

Conventions: offset 1. `tab N` is the list of the first N terms. When choosing the term at
0-based position i, the only new triples are (a(i-2k), a(i-k), candidate) with 1 ≤ k and
2k ≤ i. Three numbers x, y, z form an arithmetic progression in some order iff one of them is
the average of the other two.
-/

namespace OMA.S_oeis_a262942

/-- x, y, z form an arithmetic progression in some order. -/
def IsAP (x y z : ℕ) : Prop := 2 * x = y + z ∨ 2 * y = x + z ∨ 2 * z = x + y

/-- The next term after the list `l` of earlier terms. -/
noncomputable def nxt (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ ∀ k : ℕ, 1 ≤ k → 2 * k ≤ l.length →
    ¬ IsAP (l.getD (l.length - 2 * k) 0) (l.getD (l.length - k) 0) m}

/-- The list of the first N terms. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | N + 1 => tab N ++ [nxt (tab N)]

/-- A262942(n) for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a262942
