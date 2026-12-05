import Mathlib

/-!
# OEIS A095811: Greatest number not divisible by 4 with exactly n partitions into three squares

Source: https://oeis.org/A095811
Credit: Sudharsan Rajendiran

A095811(n) (offset 1) is the greatest number, not divisible by 4, having exactly `n` partitions
into three squares, where a square can be zero. The OEIS entry says that the listed values are
conjectured (its Mathematica program only checks numbers up to `10^6`). We state the conjecture
that the 30 listed data terms are correct: for each `1 ≤ n ≤ 30`, the listed value is the greatest
element of the set of numbers `m` with `4 ∤ m` and exactly `n` such partitions (in particular this
set is bounded above).

Conventions: `r m` counts triples `(a, b, c)` with `a ≤ b ≤ c` (zero allowed) and
`a^2 + b^2 + c^2 = m` (a partition into three squares, order disregarded). `vals` lists the 30 OEIS
data terms, so the value for `n` is `vals.getD (n - 1) 0`.
-/

namespace OMA.S_oeis_a095811

/-- The number of partitions of `m` into three squares (zero allowed, order disregarded). -/
def r (m : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m).card

/-- The 30 data terms of A095811, for `n = 1, ..., 30`. -/
def vals : List ℕ :=
  [427, 1555, 3763, 6307, 13843, 16003, 21547, 34483, 48427, 54763, 85507, 90787, 111763, 103387,
    166147, 137083, 222643, 211843, 289963, 253507, 296587, 319867, 462883, 375523, 393187,
    546067, 502483, 532123, 615883, 590947]

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 30 →
    IsGreatest {m : ℕ | ¬ 4 ∣ m ∧ r m = n} (vals.getD (n - 1) 0) := by
  sorry

end OMA.S_oeis_a095811
