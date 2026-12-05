import Mathlib

/-!
# A292179: Decimal expansion of: Sum_{n>=1} (1/2 - 1/2^n)^n / n.

Source: https://oeis.org/A292179
Credit: @xor2k

Peter Bala (Mar 02 2025), in the comments of A292179:
  Conjecture: Sum_{n in Z - {0}} (x - a^n)^n / n = -log(1 - x) for |x| < 1 and |a| < 1.

The entry explains the context: the constant of A292179 plus A292178 equals log(2), by the
identity Sum_{n<>0} (x - x^n)^n / n = -log(1-x) at x = 1/2; Bala's conjecture is the
two-parameter generalisation (a in place of the base x of the powers).

Conventions and reading choices (review flags):
* x and a are complex numbers and |.| is the complex modulus; the real case is the
  restriction to real x and a (for real x with |x| < 1 the principal complex log of 1 - x is
  the real log). log is the principal branch `Complex.log`.
* a ^ n with n a negative integer needs a ≠ 0, so the hypothesis is 0 < |a| < 1, stated as
  a ≠ 0 and |a| < 1. For a = 0 the terms with n < 0 are undefined (in Lean they become
  -x^(-m)/m, whose sum diverges); this is an edge slip of the entry's range.
* The bilateral sum over n in Z - {0} is read as an unconditional sum (`HasSum`) of the family
  indexed by the nonzero integers, with integer powers (`zpow`). The family is absolutely
  summable, so this implies that the two one-sided series (n >= 1 and n <= -1) converge
  absolutely and that their sum, as well as the symmetric sum over n >= 1 of the n-th plus the
  (-n)-th term, equals -log(1-x): every reasonable reading of the sentence gives the same value.

Numerical check: a Python copy of the series (both one-sided parts summed separately) agrees
with -log(1 - x) to about 1e-11 for 4000 random real and complex x, a in the range (worst case
near |a| = 0.9). The constant of A292179, Sum_{n>=1} (1/2 - 1/2^n)^n / n = 0.06651104177...,
computed in exact rational arithmetic; compared with DATA: identical for the first 40 terms.
The constant itself is not needed for the statement (the conjecture does not involve it).
-/

namespace OMA.S_oeis_a292179

/-- Bala's conjecture: for complex x, a with |x| < 1 and 0 < |a| < 1,
Sum_{n in Z - {0}} (x - a^n)^n / n = -log(1 - x). -/
theorem main : ∀ x a : ℂ, ‖x‖ < 1 → a ≠ 0 → ‖a‖ < 1 →
    HasSum (fun n : {n : ℤ // n ≠ 0} => (x - a ^ (n : ℤ)) ^ (n : ℤ) / ((n : ℤ) : ℂ))
      (-Complex.log (1 - x)) := by
  sorry

end OMA.S_oeis_a292179
