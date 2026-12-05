import Mathlib

/-!
# OEIS A087319: smallest n^k + 1 with the same number of divisors as n

Source: https://oeis.org/A087319
Credit: Sudharsan Rajendiran

A087319(n) is the smallest number of the form `n^k + 1` with `τ(n^k + 1) = τ(n)`, or `0` if no
such number exists (offset 1). If `n` is a square then `a(n) = 0`; David Wasserman (May 2005)
conjectured that the other zeros among the listed terms, at `n = 12, 20, 27, 28, 45, 48, 50, 52`
and `55`, are genuine (he checked them for `k` up to `255`). We state this as: for each of these
`n`, no `k` gives `τ(n^k + 1) = τ(n)`.

Conventions: `τ(m)` is `(Nat.divisors m).card`; `k` ranges over all natural numbers (the data use
`k = 0`, e.g. `a(p) = p^0 + 1 = 2` for primes `p`).
-/

namespace OMA.S_oeis_a087319

/-- The number of divisors `τ(m)`. -/
def tau (m : ℕ) : ℕ := (Nat.divisors m).card

theorem main :
    ∀ n ∈ ({12, 20, 27, 28, 45, 48, 50, 52, 55} : Finset ℕ), ∀ k : ℕ, tau (n ^ k + 1) ≠ tau n := by
  sorry

end OMA.S_oeis_a087319
