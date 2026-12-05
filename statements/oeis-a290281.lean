import Mathlib

/-!
# OEIS A290281: `(k - 1) mod φ(k) = λ(k)`

Source: https://oeis.org/A290281
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the numbers `k` such that `(k - 1) mod φ(k) = λ(k)`, where `φ` is Euler's
totient (A000010) and `λ` is the Carmichael function (A002322) (offset 1:
`6601, 11972017, 34657141, …`). The entry states the conjecture (A. Eldar and T. Ordowski, 2019;
checked up to `2^64`): these are the numbers `k` such that `φ(k) + λ(k) = k - 1`.

Conventions:
* The terms are positive integers `k ≥ 1`. `φ` is `Nat.totient`, and `λ(k)`, the exponent of the
  multiplicative group `(ℤ/kℤ)ˣ`, is `Monoid.exponent (ZMod k)ˣ` (for `k = 1, 2` this group is
  trivial and `λ = 1`, as in A002322).
* The conjecture is the equality of the two sets of positive integers.
-/

namespace OMA.S_oeis_a290281

/-- The Carmichael function `λ(k)`: the exponent of `(ℤ/kℤ)ˣ`. -/
noncomputable def carmichael (k : ℕ) : ℕ :=
  Monoid.exponent (ZMod k)ˣ

/-- The conjecture stated in the entry: `(k - 1) mod φ(k) = λ(k)` iff `φ(k) + λ(k) = k - 1`,
for every `k ≥ 1`. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    ((k - 1) % k.totient = carmichael k ↔ k.totient + carmichael k = k - 1) := by
  sorry

end OMA.S_oeis_a290281
