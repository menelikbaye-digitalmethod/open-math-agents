import Mathlib

/-!
# A060298: Number of powers x^y (x,y > 1) with n digits.

Source: https://oeis.org/A060298
Credit: @xor2k

Robert G. Wilson v (Aug 29 2012), in the comment section of A060298:
  Conjectures:
  Limit_{n->oo} a(2n)/10^n = 1 - 1/sqrt(10).
  Limit_{n->oo} a(2n-1)/10^n = 1/sqrt(10) - 1/10.
(The entry adds: These follow from the Formula. - Robert Israel, Apr 29 2020.) Both limits are
stated, as one conjunction. The later comment of the entry on a(n)/a(n-1) (Bernard Schott, 2023)
is a separate remark and is not part of this statement.

Conventions:
* REVIEW FLAG, reading of the name: a(n) counts PAIRS (x, y) of integers x ≥ 2, y ≥ 2 such that
  x^y has exactly n decimal digits, i.e. 10^(n-1) ≤ x^y < 10^n; it does not count distinct values
  (64 = 2^6 = 4^3 = 8^2 is counted three times). This is forced by the DATA (a(2) = 12, while only
  8 distinct perfect powers have two digits) and it agrees with the Formula of the entry,
  a(n) = Sum_{y=2..floor(n*log_2(10))} (ceiling(10^(n/y)) - ceiling(10^((n-1)/y))) for n ≥ 2,
  which counts for each exponent y the bases x with 10^((n-1)/y) ≤ x < 10^(n/y). The base x = 1
  is excluded (x > 1 in the name; a(1) = 3 from 4, 8, 9). The definition below is the count of
  pairs itself (a `Set.ncard` of a finite set), not the Formula.
* Offset 1. `a 0` is the junk value 0 (no pair); it plays no role in the limits. In the second
  limit `2 * n - 1` is truncated subtraction, which only affects n = 0.
* The limits are limits of real sequences as n tends to infinity.

Numerical check: a Python copy of the definition (count of pairs) gives
3, 12, 34, 94, 263, 768, 2333, 7167, 22291, 69751, 219081, 689736, 2174856, 6864354, 21679391,
68497906, 216485583, 684323923, 2163459803, 6840258025, ... for n = 1, 2, ...; compared with DATA:
identical for all 27 terms of the entry (brute force over pairs for n ≤ 5, integer roots beyond).
-/

namespace OMA.S_oeis_a060298

/-- A060298 (offset 1): the number of pairs (x, y) with x, y ≥ 2 such that x^y has n digits. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {p : ℕ × ℕ | 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ 10 ^ (n - 1) ≤ p.1 ^ p.2 ∧ p.1 ^ p.2 < 10 ^ n}

/-- Wilson's conjectures: both limits. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a (2 * n) : ℝ) / 10 ^ n) Filter.atTop
      (nhds (1 - 1 / Real.sqrt 10)) ∧
    Filter.Tendsto (fun n : ℕ => (a (2 * n - 1) : ℝ) / 10 ^ n) Filter.atTop
      (nhds (1 / Real.sqrt 10 - 1 / 10)) := by
  sorry

end OMA.S_oeis_a060298
