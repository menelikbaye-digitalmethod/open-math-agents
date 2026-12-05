import Mathlib

/-!
# OEIS A280134: primes 4(n-k-1)+3 paired with primes 4k+3 ≤ n

Source: https://oeis.org/A280134
Credit: Sudharsan Rajendiran

A280134(n) is the number of primes of the form `4(n - k - 1) + 3` where `0 ≤ k` and `4k + 3` is a
prime `≤ n`. The entry (Juri-Stepan Gerasimov) conjectures (1) that `a(n) > 0` for `n ≥ 11`; this is
the first part of a Goldbach-like conjecture in A001031. We state conjecture (1); conjecture (2) of
the entry concerns the different sequence A278287 and is not included.

Conventions: offset 1. `a n` counts the `k` with `4k + 3 ≤ n` such that both `4k + 3` and
`4(n - k - 1) + 3` are prime (for such `k` we have `k + 1 ≤ n`, so the subtraction is exact); this
reproduces the listed data.
-/

namespace OMA.S_oeis_a280134

/-- A280134(n). -/
def a (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k =>
    4 * k + 3 ≤ n ∧ (4 * k + 3).Prime ∧ (4 * (n - k - 1) + 3).Prime).card

/-- Conjecture (1): `a(n) > 0` for all `n ≥ 11`. -/
theorem main : ∀ n : ℕ, 11 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a280134
