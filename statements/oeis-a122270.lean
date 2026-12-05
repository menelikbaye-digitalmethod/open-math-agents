import Mathlib

/-!
# A122270: numbers `m` such that the numerator of the Bernoulli number `B_m` is divisible by a cube

Source: https://oeis.org/A122270
Credit: @trnorga

The entry's sequence is `250, 686, 750, 1250, 1372, 1750, ...`: the numbers `m` for which the
numerator of `B_m` is divisible by a cube. Its first two terms are `250 = 2 * 5^3` and
`686 = 2 * 7^3`, as the entry's EXAMPLE section records.

The conjecture formalised here is the first sentence of the `Conjecture` comment of the entry
(Alexander Adamchuk): for every regular prime `p > 3` and every integer `k > 0`, the numerator of
the Bernoulli number `B_{2 * p^k}` is divisible by `p^k`.

The same comment states two further sentences, which are recorded here but are NOT part of `main`
(a conjunction of claims is a weaker target than the sharpest single one):
- for every regular prime `p > 3` and `k > 0`, `m = 2 * p^k` is the smallest index whose Bernoulli
  numerator is divisible by `p^k`;
- for every regular prime `p > 3` and `k > 0`, every `m` whose Bernoulli numerator is divisible by
  `p^k` has the form `m = 2 * s * p^k` with `s > 0`.

Conventions used below:
- a prime `p` is regular when it divides the numerator of none of `B_2, B_4, ..., B_{p-3}`, the
  standard definition (as in A000928); `bernoulli` is Mathlib's Bernoulli number and the sign
  convention for `B_1` is irrelevant for even indices;
- the exponent `p ^ k` is computed in `ℕ`, so the index `2 * p ^ k` is a natural number;
- divisibility is in `ℤ`, where `(bernoulli n).num` lives (the numerator of a rational).
-/

namespace OMA.S_oeis_a122270

/-- The defining property of A122270: `m` is a positive even index whose Bernoulli numerator is
divisible by the cube of a prime. Odd `m > 1` are excluded because `B_m = 0` there and `0` is
divisible by every cube, whereas the entry's data contains only even indices. -/
def IsA122270 (m : ℕ) : Prop :=
  0 < m ∧ Even m ∧ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ 3 ∣ (bernoulli m).num

/-- A122270 as a sequence, offset 0: `a n` is the `n`-th positive even index whose Bernoulli
numerator is divisible by a prime cube (so `a 0 = 250`, the entry's `a(1)`). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsA122270 n

/-- A prime `p` is regular when it divides the numerator of none of `B_2, B_4, ..., B_{p-3}`. -/
def IsRegularPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∀ k : ℕ, k ∈ Finset.Icc 2 (p - 3) → Even k → ¬ (p : ℤ) ∣ (bernoulli k).num

theorem main :
    ∀ p k : ℕ, IsRegularPrime p → 3 < p → 0 < k →
      (p : ℤ) ^ k ∣ (bernoulli (2 * p ^ k)).num := by
  sorry

end OMA.S_oeis_a122270
