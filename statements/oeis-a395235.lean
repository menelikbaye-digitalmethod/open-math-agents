import Mathlib

/-!
# A395235: Powerful numbers of the form k^2 - 2.

Source: https://oeis.org/A395235
Credit: @quenzburn

Comment of A395235: *Note that k^2 - 4k + 4, k^2 - 2k + 1, and k^2 - 2 are powerful numbers in
arithmetic progression. van Doorn proves that this sequence is infinite (by constructing an
explicit infinite subsequence) and conjectures that, infinitely often, the three terms are
consecutive as powerful numbers, which would disprove a conjecture of Erdős.*

Reference: W. van Doorn, Three-term arithmetic progressions of consecutive powerful numbers,
arXiv:2605.06697 [math.NT] (2026): infinitely many three-term progressions N, N + d, N + 2d of
powerful numbers exist with d = 2 sqrt(N) + 1. With N = (k - 2)^2 the three terms are
(k - 2)^2, (k - 1)^2 and k^2 - 2, so this is the statement that k^2 - 2 is powerful for
infinitely many k.

Conventions:
* A positive integer n is powerful (A001694) when p^2 divides n for every prime p dividing n.
  As in A001694, 1 is powerful; it is not of the form k^2 - 2 anyway.
* k ranges over the integers k >= 2, so that k^2 - 2 is positive and the natural subtraction is
  exact (k = 0, 1 give negative values). The first terms are 130576327 = 11427^2 - 2 and
  8905398244301708746029223.
* `main` states the result proved by van Doorn: the sequence is infinite. The conjecture about
  consecutive powerful numbers is open and not stated here. The formula
  a(n) < 68200709735854334^n of the entry is not part of `main`.
-/

namespace OMA.S_oeis_a395235

/-- `n` is powerful (A001694): `n > 0` and `p ^ 2 ∣ n` for every prime `p ∣ n`. -/
def IsPowerful (n : ℕ) : Prop :=
  0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

/-- `N` is a term of A395235: a powerful number of the form `k ^ 2 - 2` with `k ≥ 2`. -/
def IsTerm (N : ℕ) : Prop :=
  IsPowerful N ∧ ∃ k : ℕ, 2 ≤ k ∧ N = k ^ 2 - 2

/-- van Doorn (2026): A395235 is infinite. -/
theorem main : {N : ℕ | IsTerm N}.Infinite := by
  sorry

end OMA.S_oeis_a395235
