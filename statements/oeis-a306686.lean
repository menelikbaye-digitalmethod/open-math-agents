import Mathlib

/-!
# OEIS A306686: expomorphic numbers relative to base 9

Source: https://oeis.org/A306686
Credit: Sudharsan Rajendiran

A306686 lists the values of `n` such that `9^n` ends in `n` (expomorphic numbers relative to base 9).
Following the Crux Mathematicorum definition quoted in the entry, a number `k` is an `n`-digit
expomorphic number relative to base `b` if `k` has (at most) `n` decimal digits, leading zeros
allowed, and `b^k` ends in the `n` digits of `k`, i.e. `k < 10^n` and `b^k ≡ k (mod 10^n)`.
(The OEIS terms are those of these numbers that have no leading zero.)

The entry conjectures: if `k(n)` is expomorphic relative to base `b`, then the next one, `k(n+1)`,
consists of the last `n+1` digits of `b^k(n)`. We state this for the base of this entry, `b = 9`:
for every `n ≥ 1` and every `n`-digit expomorphic `k`, the number `b^k mod 10^(n+1)` is an
`(n+1)`-digit expomorphic number. (For `n = 0` the claim fails trivially, and for some other bases,
e.g. `b = 13`, `n = 1`, `k = 7`, it fails, so we do not state it for general `b`.)
-/

namespace OMA.S_oeis_a306686

/-- `k` is an `n`-digit expomorphic number relative to base `b` (leading zeros allowed):
`k < 10^n` and `b^k` ends in the last `n` digits `k`. -/
def IsExpomorphic (b n k : ℕ) : Prop :=
  k < 10 ^ n ∧ b ^ k % 10 ^ n = k

theorem main :
    ∀ n k : ℕ, 1 ≤ n → IsExpomorphic 9 n k → IsExpomorphic 9 (n + 1) (9 ^ k % 10 ^ (n + 1)) := by
  sorry

end OMA.S_oeis_a306686
