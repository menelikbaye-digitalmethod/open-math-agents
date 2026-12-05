import Mathlib

/-!
# OEIS A119506: the e-th digit of e (digit 0 read as 10)

Source: https://oeis.org/A119506
Credit: @max-otc

Claim: the sequence is non-repeating (and infinite). Non-repeating is read as 'not eventually periodic'.
Conventions: offset 1. The digits of e = 2.718281828... are indexed from 1, with 2 as digit 1.
d k is the k-th digit of e, with 0 read as 10. a n = d (d n), i.e. the digit of e at position d n.
Not stated here: infiniteness, since the sequence is defined for every n ≥ 1 and this is trivial.
-/

namespace OMA.S_oeis_a119506

/-- The k-th digit of e (k ≥ 1, the leading 2 is digit 1), with the digit 0 replaced by 10. -/
noncomputable def d (k : ℕ) : ℕ :=
  if (⌊Real.exp 1 * 10 ^ (k - 1)⌋₊ % 10) = 0 then 10 else ⌊Real.exp 1 * 10 ^ (k - 1)⌋₊ % 10

/-- A119506: the d(n)-th digit of e, for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := d (d n)

theorem main : ¬ ∃ N p : ℕ, 1 ≤ N ∧ 0 < p ∧ ∀ n ≥ N, a (n + p) = a n := by
  sorry

end OMA.S_oeis_a119506
