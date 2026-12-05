import Mathlib

/-!
# A189024: number of primes in the range `(n - sqrt(n), n]`

Source: https://oeis.org/A189024
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A189024(n) (offset 1) is the number of primes in the range `(n - sqrt(n), n]` (the lower bound
is excluded and `n` is included): 0, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 2, ...

Conjecture (OEIS comment): the last zero term appears to be `a(126)`; that is, for every
`n > 126` there is a prime `p` with `n - sqrt(n) < p <= n`. The entry relates this to
Oppermann's conjecture.

Formalization notes:
* The zeros among the listed terms are `a(1)`, `a(125)` and `a(126)`; a sieve finds no other
  zero up to `2*10^6`.
* The inequality `n - sqrt(n) < p` is stated in the real numbers.
-/

namespace OMA.S_oeis_a189024

/-- For every `n > 126` there is a prime in `(n - √n, n]`. -/
theorem main :
    ∀ n : ℕ, 126 < n → ∃ p : ℕ, p.Prime ∧ (n : ℝ) - Real.sqrt (n : ℝ) < (p : ℝ) ∧ p ≤ n := by
  sorry

end OMA.S_oeis_a189024
