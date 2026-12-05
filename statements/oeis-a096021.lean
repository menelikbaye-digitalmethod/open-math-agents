import Mathlib

/-!
# OEIS A096021: Greatest number not divisible by 4 with exactly n partitions into three distinct positive squares

Source: https://oeis.org/A096021
Credit: Sudharsan Rajendiran

A096021(n) (offset 1) is the greatest number, not divisible by 4, having exactly `n` partitions
into three distinct positive squares. The OEIS entry says that the listed values are conjectured
(its Mathematica program only checks numbers up to `10^6`). We state the conjecture that the 30
listed data terms are correct: for each `1 ≤ n ≤ 30`, the listed value is the greatest element of
the set of numbers `m` with `4 ∤ m` and exactly `n` such partitions (in particular this set is
bounded above).

Conventions: `r m` counts triples `(a, b, c)` with `0 < a < b < c` and `a^2 + b^2 + c^2 = m`
(a partition into three distinct positive squares, order disregarded). `vals` lists the 30 OEIS
data terms, so the value for `n` is `vals.getD (n - 1) 0`.
-/

namespace OMA.S_oeis_a096021

/-- The number of partitions of `m` into three distinct positive squares. -/
def r (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m).card

/-- The 30 data terms of A096021, for `n = 1, ..., 30`. -/
def vals : List ℕ :=
  [1507, 4323, 5947, 10707, 19723, 30067, 34483, 47107, 58843, 77683, 111763, 106723, 126043,
    166147, 164803, 222643, 217627, 232243, 289963, 319243, 300787, 319867, 462883, 393187,
    546067, 532123, 502483, 615883, 662803, 606643]

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 30 →
    IsGreatest {m : ℕ | ¬ 4 ∣ m ∧ r m = n} (vals.getD (n - 1) 0) := by
  sorry

end OMA.S_oeis_a096021
