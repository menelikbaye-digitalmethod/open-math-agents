import Mathlib

/-!
# OEIS A328899: repunit indices setting records for the number of distinct prime factors

Source: https://oeis.org/A328899
Credit: Sudharsan Rajendiran

A328899 lists the numbers `k ≥ 1` such that the `k`-th repunit `(10^k - 1)/9` sets a new record for
the number of distinct prime factors, i.e. it has more distinct prime factors than every earlier
repunit (`k = 1` is the first record, with `0` prime factors). The data are
1, 2, 3, 6, 12, 18, 24, 30, 42, 60, 84, 96, 120, 168, 180, 210, 240, 252, 300, 360, 420, 630, 660.
Chai Wah Wu (Nov 01 2019) conjectured: a(24) = 840, a(25) = 1260, a(26) = 1680, a(27) = 1980,
a(28) = 2520, a(29) = 3360, a(30) = 3780, a(31) = 3960, a(32) = 4620, a(33) = 5040, a(34) = 6300,
a(35) = 7560, a(36) = 9240, a(37) = 10080. We state all these values as a conjunction.

Conventions: the number of distinct prime factors of `m` is `m.primeFactors.card`; `a n` (offset 1)
is `Nat.nth IsRecord (n - 1)`, the `n`-th record index in increasing order.
-/

namespace OMA.S_oeis_a328899

/-- The `k`-th repunit `(10^k - 1)/9`. -/
def repunit (k : ℕ) : ℕ := (10 ^ k - 1) / 9

/-- `k ≥ 1` is a record: the `k`-th repunit has more distinct prime factors than every earlier one. -/
def IsRecord (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k → (repunit j).primeFactors.card < (repunit k).primeFactors.card

/-- A328899(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

theorem main :
    a 24 = 840 ∧ a 25 = 1260 ∧ a 26 = 1680 ∧ a 27 = 1980 ∧ a 28 = 2520 ∧ a 29 = 3360 ∧
    a 30 = 3780 ∧ a 31 = 3960 ∧ a 32 = 4620 ∧ a 33 = 5040 ∧ a 34 = 6300 ∧ a 35 = 7560 ∧
    a 36 = 9240 ∧ a 37 = 10080 := by
  sorry

end OMA.S_oeis_a328899
