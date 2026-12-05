import Mathlib

/-!
# A294730: smallest twin prime pair average with exactly `2n` divisors

Source: https://oeis.org/A294730
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the smallest average `≥ 6` of a twin
prime pair that has exactly `2n` divisors, `0` if no such pair exists.

Conjecture (verbatim in the comments of A294730): `a(n) = 0` for prime
`n` with the only exceptions given by `n = A181490(k) + 1` (A181490
enumerates the `k` such that `3*2^k - 1` and `3*2^k + 1` are twin
primes) — i.e. if prime `n` admits a qualifying twin pair, then `n - 1`
is a term of A181490.

## Encoding

* `twavg m` says `m` is the average of a twin prime pair.
* `main` states the conjecture in the contrapositive direction stated
  verbatim: existence of a qualifying pair for prime `n` forces
  `n - 1 ∈ A181490`.
-/

namespace OMA.S_oeis_a294730

/-- `m` is the average of a twin prime pair: `m - 1` and `m + 1` are
both prime. -/
def twavg (m : ℕ) : Prop := (m - 1).Prime ∧ (m + 1).Prime

/-- The conjecture of A294730: for prime `n`, if some twin prime
average `≥ 6` has exactly `2n` divisors (i.e. `a(n) ≠ 0`), then
`n = k + 1` with `3*2^k - 1` and `3*2^k + 1` twin primes — the only
exceptions being `n = A181490(k) + 1`. -/
theorem main :
    ∀ n : ℕ, n.Prime →
      (∃ m : ℕ, 6 ≤ m ∧ twavg m ∧ m.divisors.card = 2 * n) →
        ∃ k : ℕ, n = k + 1 ∧
          (3 * 2 ^ k - 1).Prime ∧ (3 * 2 ^ k + 1).Prime := by
  sorry

end OMA.S_oeis_a294730
