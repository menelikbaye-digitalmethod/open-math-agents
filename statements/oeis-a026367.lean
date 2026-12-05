import Mathlib

/-!
# A026367: a(n) = least k such that s(k) = n, where s = A026366.

Source: https://oeis.org/A026367 and https://oeis.org/A026366 (OEIS Foundation, CC BY-SA 4.0)

Definition of s = A026366 (offset 1): a(n) = a(m) if a(m) has already occurred exactly once and
n = a(m)+2m, else a(n) = least positive integer that has not yet occurred.
So s = 1, 2, 1, 3, 4, 2, 5, 6, 7, 8, 3, 9, 10, 4, ...

A026367 (offset 1): 1, 2, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16, ...

Conjecture (OEIS A026367, Clark Kimberling): -1 < n*r - a(n) < 2 for n>=1, where
r = (1 + sqrt(3))/2.

Formalization notes:
* The sequence is defined from the name of the entry (the defining rule of A026366), not from
  the comments of the entry.
* `terms n` is the list `[s(1), ..., s(n)]`. Given the list `l = [s(1), ..., s(n-1)]` of the
  earlier terms (so `n = l.length + 1`), `nextTerm l` is `s(n)`: if some index `m` with
  `1 ≤ m ≤ n - 1` has `s(m)` occurring exactly once in `l` and `n = s(m) + 2*m`, then
  `s(n) = s(m)` (the least such `m` is taken; in fact there is at most one), and otherwise
  `s(n)` is the least positive integer not in `l`. In `l`, the term `s(m)` is `l.getD (m - 1) 0`.
  In particular `s(1) = 1`. The fallback value `0` of the last branch is never used.
* `s n` is `s(n)` for `n ≥ 1`, and `a n` is the least `k ≥ 1` with `s k = n` (every positive
  integer occurs in `s`, so the infimum is attained).
-/

namespace OMA.S_oeis_a026367

/-- The term of A026366 following the list `l` of all earlier terms. -/
noncomputable def nextTerm (l : List ℕ) : ℕ := by
  classical
  exact
    if h : ∃ m, 1 ≤ m ∧ m ≤ l.length ∧ l.count (l.getD (m - 1) 0) = 1 ∧
        l.length + 1 = l.getD (m - 1) 0 + 2 * m then
      l.getD (Nat.find h - 1) 0
    else
      if h' : ∃ x, 0 < x ∧ x ∉ l then Nat.find h' else 0

/-- `terms n = [s(1), ..., s(n)]`, the first `n` terms of A026366. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++ [nextTerm (terms n)]

/-- `s n = A026366(n)` for `n ≥ 1`. -/
noncomputable def s (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- `a n = A026367(n)`: the least `k ≥ 1` with `s k = n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ s k = n}

/-- Conjecture: -1 < n * r - a(n) < 2 for all n >= 1, where r = (1 + sqrt 3) / 2. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      -1 < (n : ℝ) * ((1 + Real.sqrt 3) / 2) - (a n : ℝ) ∧
      (n : ℝ) * ((1 + Real.sqrt 3) / 2) - (a n : ℝ) < 2 := by
  sorry

end OMA.S_oeis_a026367
