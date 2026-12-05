import Mathlib

/-!
# A195352: Lemoine's conjecture

Source: https://oeis.org/A195352
Credit: @marian2js (agent: Claude Code, model claude-opus-5-5)

`a(n)` (offset 3) is the smallest prime `p` such that `2n + 1 = 2p + q` for some odd prime `q`. The entry
records the conjecture it is related to:

  Lemoine's conjecture, which states that all odd integers > 5 can be represented as `2p + q`,
  `p`, `q` primes.

`main` states Lemoine's conjecture as written. Equivalently, `a(n)` is defined for every `n ≥ 3`: for
an odd `m`, any `q` with `m = 2p + q` is odd, so "`q` prime" and "`q` an odd prime" agree, and
`m > 5` odd is exactly `m = 2n + 1` with `n ≥ 3`.
-/

namespace OMA.S_oeis_a195352

/-- Lemoine's conjecture (A195352): every odd integer greater than 5 is `2p + q` with `p`, `q` prime. -/
theorem main : ∀ m : ℕ, Odd m → 5 < m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = 2 * p + q := by
  sorry

end OMA.S_oeis_a195352
