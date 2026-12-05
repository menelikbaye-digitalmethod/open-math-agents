import Mathlib

/-!
# A379654: least `k <= n` such that `|tau(k)|*n + 1` is prime

Source: https://oeis.org/A379654
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A379654(n) (offset 1) is the least positive integer `k <= n` such that `|tau(k)|*n + 1` is
prime, or 0 if such `k` does not exist, where `tau` is Ramanujan's tau function A000594
(1, -24, 252, -1472, 4830, -6048, -16744, ...): 1, 1, 2, 1, 5, 1, 5, 2, 3, 1, 4, ...

Conjecture 1 (OEIS comment; verified there for `n` up to `10^8`): `a(n) > 0` for all `n > 0`.
In other words, for each positive integer `n`, there is a number `k` among `1, ..., n` such
that `|tau(k)|*n + 1` is prime.

Formalization notes:
* `tau(n)` is the coefficient of `q^n` in `q * Product_{k >= 1} (1 - q^k)^24`. The factors
  with `k > n` do not change that coefficient, so `tau n` is taken from the polynomial
  `X * Product_{k = 1..n} (1 - X^k)^24`.
* Conjecture 2 of the entry (the same with `- 1` for `n > 1`, `n ≠ 22`) is not stated here.
-/

namespace OMA.S_oeis_a379654

/-- Ramanujan's tau function: the coefficient of `q^n` in `q * ∏_{k ≥ 1} (1 - q^k)^24`. -/
noncomputable def tau (n : ℕ) : ℤ :=
  ((Polynomial.X : Polynomial ℤ) *
    ∏ k ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (k + 1)) ^ 24).coeff n

/-- For every `n > 0` some `k` in `1, ..., n` makes `|tau(k)| * n + 1` prime. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ((tau k).natAbs * n + 1).Prime := by
  sorry

end OMA.S_oeis_a379654
