import Mathlib

/-!
# A026363: a(n) is the least k such that s(k) = n, where s = A026362.

Source: https://oeis.org/A026363 and https://oeis.org/A026362 (OEIS Foundation, CC BY-SA 4.0)

Definition of s = A026362 (offset 1): a(n) = a(m) if a(m) has already occurred exactly once and
n = a(m)+2m-1, else a(n) = least positive integer that has not yet occurred.
So s = 1, 1, 2, 3, 4, 5, 2, 6, 7, 3, 8, 9, 4, ...

Conjecture (OEIS A026363, Clark Kimberling): -1 < n*r - a(n) < 2 for n>=1, where
r = (1 + sqrt(3))/2.

Formalization notes:
* `terms n` is the list `[s(1), ..., s(n)]`. Given the list `l = [s(1), ..., s(n-1)]` of the
  earlier terms (so `n = l.length + 1`), `nextTerm l` is `s(n)`: if some index `m` with
  `1 ≤ m ≤ n - 1` has `s(m)` occurring exactly once in `l` and `n = s(m) + 2*m - 1`, then
  `s(n) = s(m)` (the least such `m` is taken; in fact there is at most one), and otherwise
  `s(n)` is the least positive integer not in `l`. In `l`, the term `s(m)` is `l.getD (m - 1) 0`.
  In particular `s(1) = 1`. The fallback value `0` of the last branch is never used.
* `s n` is `s(n)` for `n ≥ 1`, and `a n` is the least `k ≥ 1` with `s k = n` (every positive
  integer occurs in `s`, so the infimum is attained).
* First terms of `a`: 1, 3, 4, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18, 19, 20, ...
-/

namespace OMA.S_oeis_a026363

/-- The term of A026362 following the list `l` of all earlier terms. -/
noncomputable def nextTerm (l : List ℕ) : ℕ := by
  classical
  exact
    if h : ∃ m, 1 ≤ m ∧ m ≤ l.length ∧ l.count (l.getD (m - 1) 0) = 1 ∧
        l.length + 1 = l.getD (m - 1) 0 + 2 * m - 1 then
      l.getD (Nat.find h - 1) 0
    else
      if h' : ∃ x, 0 < x ∧ x ∉ l then Nat.find h' else 0

/-- `terms n = [s(1), ..., s(n)]`, the first `n` terms of A026362. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => terms n ++ [nextTerm (terms n)]

/-- `s n = A026362(n)` for `n ≥ 1`. -/
noncomputable def s (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- `a n = A026363(n)`: the least `k ≥ 1` with `s k = n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ s k = n}

/-- Conjecture: -1 < n * r - a(n) < 2 for all n >= 1, where r = (1 + sqrt 3) / 2. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      -1 < (n : ℝ) * ((1 + Real.sqrt 3) / 2) - (a n : ℝ) ∧
      (n : ℝ) * ((1 + Real.sqrt 3) / 2) - (a n : ℝ) < 2 := by
  sorry

end OMA.S_oeis_a026363
