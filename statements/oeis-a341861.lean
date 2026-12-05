import Mathlib

/-!
# OEIS A341861: primes among 2p+1, 4p+1, ..., (p-1)p+1

Source: https://oeis.org/A341861
Credit: Sudharsan Rajendiran

A341861(n) is the number of primes among the `(p-1)/2` numbers `2p+1, 4p+1, ..., (p-1)p+1`, where
`p = prime(n)` (offset 2; data 1, 1, 2, 3, 4, 3, 2, 4, ...). The entry notes that by Dirichlet's
theorem there is a prime `q` of the form `2kp + 1`, and conjectures that the smallest such `q`
satisfies `q < p^2`. (The further remark that `a(n)` seems to go to infinity is a heuristic
asymptotic observation and is not part of this statement.)

Conventions: stated for odd primes `p` (the offset starts at `prime(2) = 3`; for `p = 2` no
`4k + 1 < 4` exists). Since `(p-1)p + 1 < p^2 < (p+1)p + 1`, the conjecture is equivalent to
`a(n) ≥ 1` for all `n ≥ 2`. Checked numerically for p < 200000.
-/

namespace OMA.S_oeis_a341861

theorem main : ∀ p : ℕ, p.Prime → 3 ≤ p →
    ∃ k : ℕ, 1 ≤ k ∧ (2 * k * p + 1).Prime ∧ 2 * k * p + 1 < p ^ 2 := by
  sorry

end OMA.S_oeis_a341861
