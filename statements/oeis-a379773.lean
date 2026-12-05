import Mathlib

/-!
# OEIS A379773: record setters in A379772

Source: https://oeis.org/A379773
Credit: Sudharsan Rajendiran

A378767 lists the numbers `k` that are not prime powers and are divisible by a cube greater than 1.
A379772 counts, for `k = A378767(n)`, the pairs `(d, k/d)` with `d ∣ k`, `d < k/d`, such that
`gcd(d, k/d)` is not in `{1, d, k/d}` and either `rad(d) ∣ k/d` or `rad(k/d) ∣ d`. A379773 lists the
numbers `k` (terms of A378767) that set records in A379772. The entry conjectures that `a(n)` is
powerful (i.e., in A286708: powerful numbers that are not prime powers) for `n ≥ 68`; `main`
states this. (The further remark that for some much larger `n` the terms may be cubefull is not a
precise claim and is not stated.)

Conventions: `rad m` is the product of the distinct prime factors of `m`. The phrase either ... or
is exclusive: exactly one of the two radical divisibilities holds (this is the reading that
reproduces the data of A379772 and A379773; e.g. for `k = 216` the pair `(12, 18)`, where both
hold, is not counted, matching the comment that `rad(j)` does not divide `i`). Prime powers follow
`IsPrimePow` (so `1` is not one, but `1` is not divisible by a cube greater than 1 anyway). A
record setter is a term `k` of A378767 whose count exceeds the count of every smaller term.
`a n = Nat.nth IsRecord (n - 1)` is A379773(n) for `n ≥ 1` (offset 1). A286708 membership is
`1 < m`, not a prime power, and `p^2 ∣ m` for every prime `p ∣ m`.
-/

namespace OMA.S_oeis_a379773

/-- The squarefree kernel `rad m`. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- Membership in A378767: not a prime power and divisible by a cube greater than 1. -/
def InA378767 (k : ℕ) : Prop := ¬ IsPrimePow k ∧ ∃ m : ℕ, 1 < m ∧ m ^ 3 ∣ k

/-- The count of A379772 at `k`. -/
def count (k : ℕ) : ℕ :=
  (k.divisors.filter (fun d => d < k / d ∧ Nat.gcd d (k / d) ≠ 1 ∧ Nat.gcd d (k / d) ≠ d ∧
    Nat.gcd d (k / d) ≠ k / d ∧
    ((rad d ∣ k / d ∧ ¬ rad (k / d) ∣ d) ∨ (rad (k / d) ∣ d ∧ ¬ rad d ∣ k / d)))).card

/-- `k` sets a record in A379772. -/
def IsRecord (k : ℕ) : Prop :=
  InA378767 k ∧ ∀ j : ℕ, j < k → InA378767 j → count j < count k

/-- A379773(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecord (n - 1)

/-- Membership in A286708: powerful numbers that are not prime powers. -/
def InA286708 (m : ℕ) : Prop :=
  1 < m ∧ ¬ IsPrimePow m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

/-- From the 68th term on, every record setter of A379772 is powerful. -/
theorem main : ∀ n : ℕ, 68 ≤ n → InA286708 (a n) := by
  sorry

end OMA.S_oeis_a379773
