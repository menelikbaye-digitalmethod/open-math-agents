import Mathlib

/-!
# A291438: Smallest prime of the form (2*n)*3^m + 1 for some m >= 0, or -1 if no such prime exists.

Source: https://oeis.org/A291438
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The OEIS entry (Martin Renner, Aug 23 2017, offset 1) says: There exist even integers 2*n such that
(2*n)*3^m + 1 is always composite. It is conjectured that the smallest one is
125050976086 = A123159(3), therefore a(62525488043) = -1.

We state the conjecture: `125050976086` is the least positive even integer `k` for which
`k * 3 ^ m + 1` is composite for every `m ≥ 0`, together with the stated consequence for the
sequence, `a(62525488043) = -1` (note `2 * 62525488043 = 125050976086`).

Conventions.
* The sequence has offset 1, so the even integers `2 * n` in question are the positive ones; this
  is the condition `0 < k ∧ Even k`. (Without `0 < k` the number `0` would qualify trivially.)
* For `k > 0` the number `k * 3 ^ m + 1` is at least `2`, so it is composite exactly when it is not
  prime; we write `¬ (k * 3 ^ m + 1).Prime`.
* The exponent `m` ranges over all natural numbers including `0`, as in the title (`m >= 0`).
* `a n` is the sequence itself: the least prime of the form `(2 * n) * 3 ^ m + 1`, and `-1` when
  there is none.
* `IsLeast` contains both halves: `125050976086` has the property (this half is known, by a covering
  set of primes) and no smaller positive even integer has it (this is the open half, the base 3
  Sierpinski problem).
-/

namespace OMA.S_oeis_a291438

open Classical in
/-- A291438: the smallest prime of the form `(2 * n) * 3 ^ m + 1` with `m ≥ 0`, or `-1` if there is
no such prime. -/
noncomputable def a (n : ℕ) : ℤ :=
  if ∃ m : ℕ, (2 * n * 3 ^ m + 1).Prime then
    ((sInf {p : ℕ | p.Prime ∧ ∃ m : ℕ, p = 2 * n * 3 ^ m + 1} : ℕ) : ℤ)
  else -1

/-- The least positive even `k` with `k * 3 ^ m + 1` composite for all `m` is `125050976086`. -/
theorem main :
    IsLeast {k : ℕ | 0 < k ∧ Even k ∧ ∀ m : ℕ, ¬ (k * 3 ^ m + 1).Prime} 125050976086 ∧
      a 62525488043 = -1 := by
  sorry

end OMA.S_oeis_a291438
