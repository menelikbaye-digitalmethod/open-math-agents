import Mathlib

/-!
# OEIS A328302: records of A328248 appear in order

Source: https://oeis.org/A328302
Credit: Sudharsan Rajendiran

A328302(n) (n > 1) is the least positive number for which it takes `n - 2` steps of the arithmetic
derivative (A003415) to reach a squarefree number; A328302(1) = 4 is the least number that never
reaches a squarefree number. Equivalently, these are the first occurrences of the values of
A328248, where A328248(k) is `1 + ` the number of arithmetic-derivative iterations needed to reach
a squarefree number from `k` (so `1` if `k` is squarefree), or `0` if no squarefree number is ever
reached. The entry (Antti Karttunen, 2019) conjectures that, after the initial two terms, A328302
also gives the positions of the records in A328248, that is, the records of A328248 appear in
order, each new record one larger than the previous one.

Reading: the records of A328248 never jump by more than one, i.e. for every `k ≥ 2`,
`A328248(k) ≤ 1 + max {A328248(j) : 1 ≤ j < k}`. (Then the first occurrence of each value `m ≥ 1`
precedes that of `m + 1`, so these first occurrences are exactly the record positions.) Checked
numerically for `k < 60000`, where the first occurrences are `1, 9, 50, 306, 5831, 20230, 52283`.

Conventions: the arithmetic derivative is `n' = Σ_{p ∣ n} v_p(n) · n / p` (so `0' = 1' = 0`);
`Squarefree 0` is false in Mathlib, matching the convention that 0 is not squarefree.
-/

namespace OMA.S_oeis_a328302

/-- The arithmetic derivative A003415. -/
def ad (n : ℕ) : ℕ := n.factorization.sum fun p e => e * (n / p)

open Classical in
/-- A328248(k): `1 +` the number of arithmetic-derivative steps needed to reach a squarefree
number from `k`, or `0` if no squarefree number is ever reached. -/
noncomputable def b (k : ℕ) : ℕ :=
  if h : ∃ i, Squarefree (ad^[i] k) then 1 + Nat.find h else 0

/-- Conjecture: new records of A328248 are always exactly one larger than the previous maximum. -/
theorem main : ∀ k : ℕ, 2 ≤ k → b k ≤ 1 + (Finset.Icc 1 (k - 1)).sup b := by
  sorry

end OMA.S_oeis_a328302
