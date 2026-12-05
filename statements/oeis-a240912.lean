import Mathlib

/-!
# The terms of A240911 outnumber the non-terms below every bound (OEIS A240912)

Source: https://oeis.org/A240912
Credit: @kristianstoyl

A240912 (J. Lowell, Apr 14 2014; 5, 7, 11, 13, 14, 17, 19, 23, 29, 31, 35, ...): "Numbers not
in A240911", where A240911 (offset 1; 1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 16, 18, 20, ...) is
"Smallest number greater than a(n-1) divisible by smallest number that is not a divisor of
a(n-1)", starting with `a(1) = 1`.

The conjecture (comment in A240912):
"Conjecture: for all N, the number of terms less than N in A240911 exceeds the number of terms
less than N in this sequence."

Conventions.
* `leastNondivisor x` is the least `q ≥ 2` that does not divide `x` (for `x ≥ 1`; `q = 1` divides
  everything, and the PARI program of A240911 also starts at 2), `nextTerm x` is the least
  multiple of it that is greater than `x`, and `a` is A240911 with `a 1 = 1`; the value `a 0 = 0`
  only completes the function and is not a term.
* `termsBelow N` is the set of terms of A240911 less than `N`, and the terms of A240912 less than
  `N` are the other positive integers less than `N`, `Finset.Ico 1 N \ termsBelow N`.
* "exceeds" is the strict inequality. For `N ≤ 1` there is no positive integer less than `N`, so
  both counts are 0 and nothing can exceed; the statement is therefore made for every `N ≥ 2`,
  from which point on A240911 has a term (namely 1) less than `N`.

Checked: `a 1, ..., a 25` are the first 25 terms of the DATA of A240911, and the positive integers
below 63 that are not among them are the first 23 terms of the DATA of A240912
(5, 7, 11, 13, 14, 17, ..., 59, 61, 62).
-/

namespace OMA.S_oeis_a240912

/-- The least `q ≥ 2` that does not divide `x` (for `x ≥ 1`). -/
def leastNondivisor (x : ℕ) : ℕ :=
  if hx : 0 < x then
    Nat.find (show ∃ q : ℕ, 2 ≤ q ∧ ¬ q ∣ x from
      ⟨x+1, by omega, Nat.not_dvd_of_pos_of_lt hx (Nat.lt_succ_self _)⟩)
  else 2

/-- The least multiple of `leastNondivisor x` that is greater than `x`. -/
def nextTerm (x : ℕ) : ℕ := (x / leastNondivisor x + 1) * leastNondivisor x

/-- A240911, offset 1 (`a 0 = 0` is a filler value). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => nextTerm (a (n+1))

/-- The terms of A240911 that are less than `N`. -/
noncomputable def termsBelow (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 N).filter (fun x => ∃ i : ℕ, 0 < i ∧ a i = x)

/-- The conjecture: below every `N ≥ 2` there are more terms of A240911 than terms of A240912. -/
theorem main :
    ∀ N : ℕ, 2 ≤ N → ((Finset.Ico 1 N) \ termsBelow N).card < (termsBelow N).card := by
  sorry

end OMA.S_oeis_a240912
