import Mathlib

/-!
# A352337: iterated deficiency chains reaching 1

Source: https://oeis.org/A352337
Credit: @Bondyboy2001

For a positive integer `m`, the source defines `A_m(1) = m` and
`A_m(k+1) = 2*A_m(k) - σ(A_m(k))`, where `σ` is the sum-of-divisors function.
The sequence A352337 consists of those `m` for which some iterate is `1`.

The recurrence is represented here with natural-number subtraction. If the integer
recurrence would become nonpositive, the truncated recurrence becomes `0` and then remains `0`;
such a chain never reaches `1`, so this representation is equivalent for both reaching
properties in the problem.

The source expresses a conditional consequence: if the only solutions of
`2*m - σ(m) = 1` are powers of two, then every term of A352337 has an iterate which is
a power of two. The conclusion excludes the degenerate starting value `m = 1` and uses a
positive exponent. Otherwise the fixed point `1 = 2^0` would make the claim trivial, which
is plainly not the intended reading.
-/

namespace OMA.S_oeis_a352337

/-- One step of the deficiency iteration, truncated into the natural numbers. -/
def step (x : ℕ) : ℕ :=
  2 * x - ArithmeticFunction.sigma 1 x

/-- The `j`-th iterate in the source's indexing, so `A m 1 = m`. -/
def A (m j : ℕ) : ℕ :=
  step^[j - 1] m

/-- Membership in A352337: some iterate is `1`. -/
def IsTerm (m : ℕ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ A m j = 1

/-- The conditional hypothesis quoted by the source: positive solutions of
`2*m - σ(m) = 1` are powers of two. -/
def DeficiencyOneOnlyPowers : Prop :=
  ∀ m : ℕ, 0 < m → 2 * m - ArithmeticFunction.sigma 1 m = 1 → ∃ r : ℕ, m = 2 ^ r

theorem main :
    DeficiencyOneOnlyPowers →
    ∀ m : ℕ, 1 < m → IsTerm m → ∃ j r : ℕ, 1 ≤ j ∧ 0 < r ∧ A m j = 2 ^ r := by
  sorry

end OMA.S_oeis_a352337
