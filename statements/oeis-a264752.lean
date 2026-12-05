import Mathlib

/-!
# OEIS A264752: first differences of the composite numbers that are not perfect powers

Source: https://oeis.org/A264752
Credit: Sudharsan Rajendiran

A264752 is the sequence of first differences of A106543, the composite numbers that are not
perfect powers (`6, 10, 12, 14, 15, 18, ...`); offset 1, so `a(n) = A106543(n+1) - A106543(n)`.
The entry states the conjecture (Gionata Neri, 2016) that `a(n) < 4` for `n > 1`.

Conventions: `k` is composite iff `1 < k` and `k` is not prime; `k` is a perfect power iff
`k = m^e` for some natural numbers `m` and `e ≥ 2`. `b n = Nat.nth IsGood (n - 1)` is A106543(n)
for `n ≥ 1`, and `a n = b (n + 1) - b n` (in `ℕ`; the sequence `b` is strictly increasing).
-/

namespace OMA.S_oeis_a264752

/-- `k` is composite and not a perfect power. -/
def IsGood (k : ℕ) : Prop := 1 < k ∧ ¬ k.Prime ∧ ¬ ∃ m e : ℕ, 2 ≤ e ∧ k = m ^ e

/-- A106543(n), for `n ≥ 1`: the `n`-th composite number that is not a perfect power. -/
noncomputable def b (n : ℕ) : ℕ := Nat.nth IsGood (n - 1)

/-- A264752(n), for `n ≥ 1`: `A106543(n+1) - A106543(n)`. -/
noncomputable def a (n : ℕ) : ℕ := b (n + 1) - b n

/-- Conjecture: `a(n) < 4` for all `n > 1`. -/
theorem main : ∀ n : ℕ, 1 < n → a n < 4 := by
  sorry

end OMA.S_oeis_a264752
