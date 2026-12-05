import Mathlib

/-!
# A240775: residues n mod 840 for which Mordell's formulas give no solution of 4/n

Source: https://oeis.org/A240775
Credit: @eltociear

The entry lists the six values n in each interval [i*840, (i+1)*840) for which Mordell's
formulas do not provide a three-Egyptian-fraction solution of 4/n, and its COMMENT states:

  Erdos and Straus conjectured that for all integers n >= 2, the rational number 4/n can be
  expressed as an Egyptian fraction with exactly three unit fractions -- that is,
  4/n = 1/x + 1/y + 1/z where x, y and z are positive integers.

The statement below is that conjecture, which the entry quotes as the reason its six residues
matter. Exactly three unit fractions means three summands 1/x, 1/y, 1/z; the numbers x, y and z
are positive integers, and repetitions are allowed, as in 4/2 = 1/1 + 1/2 + 1/2. The identity is
stated over the rationals, so the division is exact and no divisibility condition is added.
The range is n >= 2, exactly as in the source; n = 1 is not part of the conjecture.

Check that the statement is not trivially false: an exhaustive search here finds a solution for
every n with 2 <= n <= 2000, for example 4/2 = 1/1 + 1/2 + 1/2, 4/3 = 1/1 + 1/4 + 1/12,
4/5 = 1/2 + 1/4 + 1/20, 4/7 = 1/2 + 1/15 + 1/210.
-/

namespace OMA.S_oeis_a240775

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  sorry

end OMA.S_oeis_a240775
