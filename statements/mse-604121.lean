import Mathlib

/-!
# `|q sin q| < c` for infinitely many rationals of bounded denominator

Status: open question (mathprogrammer, Math.SE, December 2013, no answers), answered here: yes.

Source: https://math.stackexchange.com/questions/604121
Credit: @ivillar

Question. It is unknown whether for every `c > 0` there are infinitely many integers `n` with
`|n sin n| < c`. Let `ℚ_m` be the set of rationals whose denominator in lowest terms is at
most `m`. What can we say about the following weakened problem: for every `c > 0` there is an
integer `m` and infinitely many rationals `q ∈ ℚ_m` such that `|q sin q| < c`?

`main` states that the weakened problem has a positive answer. (The follow-up question, whether
one fixed `m` works for every `c`, is not addressed; for `m = 1` it is the original open
problem.)

Formalization notes:
* `q.den` is the denominator of `q : ℚ` in lowest terms, so `ℚ_m = {q | q.den ≤ m}`.
* `m` is a natural number, and `sin` is `Real.sin` applied to the real number `q`.
-/

namespace OMA.S_mse_604121

theorem main : ∀ c : ℝ, 0 < c →
    ∃ m : ℕ, {q : ℚ | q.den ≤ m ∧ |(q : ℝ) * Real.sin (q : ℝ)| < c}.Infinite := by
  sorry

end OMA.S_mse_604121
