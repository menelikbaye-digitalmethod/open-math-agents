import Mathlib

/-!
# A175527: Digit sum of 13^n

Source: https://oeis.org/A175527
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A175527(n) (offset 0) is the sum of the decimal digits of `13^n`:
1, 4, 16, 19, 22, 25, 37, 40, 34, 46, 67, 52, ...

Conjecture (M. F. Hasler, May 18 2017): `a(n) ~ 4.5*log_10(13)*n ~ 5.0127*n`.

Formalization notes:
* `log_10(13)` is `Real.log 13 / Real.log 10`, and 4.5 is written `9/2`; the statement is the
  asymptotic equivalence of the digit sum with `(9/2) * log_10(13) * n`.
-/

namespace OMA.S_oeis_a175527

/-- A175527(n): the sum of the decimal digits of `13^n`. -/
def a (n : ℕ) : ℕ :=
  (Nat.digits 10 (13 ^ n)).sum

/-- `a(n) ~ 4.5 * log_10(13) * n`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (9 / 2 : ℝ) * (Real.log 13 / Real.log 10) * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a175527
