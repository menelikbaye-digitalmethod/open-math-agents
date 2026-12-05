import Mathlib

/-!
# OEIS A320044: fractional parts of k^3/p above 1/2

Source: https://oeis.org/A320044
Credit: Sudharsan Rajendiran

A320044(n) is the number of positive integers `k < prime(n)/2` with `{k^3/prime(n)} > 1/2`, where
`{x} = x - floor(x)` is the fractional part. Zhi-Wei Sun (Oct 2018) states three conjectures:
1. For any prime `p ≡ 5 (mod 6)`, `card{0 < k < p/2 : {k^3/p} > 1/2} - (p+1)/6` is nonnegative and even.
2. For any prime `p` not congruent to 1 modulo 5, the number of positive integers `k < p/2` with
   `{k^5/p} > 1/2` is even.
3. For any prime `p ≡ 5 (mod 12)`, `card{0 < k < p/2 : {k^6/p} > 1/2} - (p-5)/12` is positive and odd.
We state all three as a conjunction.

Conventions: for `k, p` natural numbers, `{k^e/p} > 1/2` is equivalent to `p < 2 * (k^e % p)`, and
`k < p/2` (real division) is `2 * k < p`. `cnt e p` is the corresponding count. Since `(p+1)/6` and
`(p-5)/12` are integers in the respective cases, the differences are taken in `ℕ` after asserting the
inequality. `prime n` is the `n`-th prime, `prime 1 = 2`; the offset of the sequence is 1.
-/

namespace OMA.S_oeis_a320044

/-- The number of `0 < k < p/2` with `{k^e/p} > 1/2`. -/
def cnt (e p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun k => 0 < k ∧ 2 * k < p ∧ p < 2 * (k ^ e % p))).card

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A320044(n) = `cnt 3 (prime n)`. -/
noncomputable def a (n : ℕ) : ℕ := cnt 3 (prime n)

/-- Sun's three conjectures. -/
theorem main :
    (∀ p : ℕ, p.Prime → p % 6 = 5 → (p + 1) / 6 ≤ cnt 3 p ∧ Even (cnt 3 p - (p + 1) / 6)) ∧
      (∀ p : ℕ, p.Prime → p % 5 ≠ 1 → Even (cnt 5 p)) ∧
      (∀ p : ℕ, p.Prime → p % 12 = 5 → (p - 5) / 12 < cnt 6 p ∧ Odd (cnt 6 p - (p - 5) / 12)) := by
  sorry

end OMA.S_oeis_a320044
