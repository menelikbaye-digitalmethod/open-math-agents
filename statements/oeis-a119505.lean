import Mathlib

/-!
# OEIS A119505: the Pi-th digit of Pi (digit 0 read as 10)

Source: https://oeis.org/A119505

Credit: @max-otc

Claim: the values taken by the sequence are exactly 1,2,3,4,5,6,9, and the sequence is nonrepeating (not eventually periodic) and nonterminating (defined for every n ≥ 1).
Conventions: positions of digits of Pi start at 1 (D 1 = 3, D 2 = 1, D 3 = 4, ...). a n = D v, where v = D n, or 10 if D n = 0. Offset 1.
'Nonrepeating' is read as not eventually periodic. Nonterminating holds trivially because a is total.
-/

namespace OMA.S_oeis_a119505

/-- The i-th decimal digit of Pi, counting the leading 3 as position 1. -/
noncomputable def D (i : ℕ) : ℕ := (⌊Real.pi * 10 ^ (i - 1)⌋₊) % 10

/-- A119505: the D n -th digit of Pi, where a digit 0 is read as 10. -/
noncomputable def a (n : ℕ) : ℕ := D (if D n = 0 then 10 else D n)

theorem main :
    {m : ℕ | ∃ n, 1 ≤ n ∧ a n = m} = {1, 2, 3, 4, 5, 6, 9} ∧
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → a (n + p) = a n := by
  sorry

end OMA.S_oeis_a119505
