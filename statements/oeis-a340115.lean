import Mathlib

/-!
# OEIS A340115: Largest prime that is a concatenation of a 1-digit, 2-digit, ..., n-digit cube

Source: https://oeis.org/A340115
Credit: Sudharsan Rajendiran

A340115(n) (offset 1) is the largest prime whose decimal expansion consists of the concatenation of
a 1-digit cube, a 2-digit cube, ..., and an n-digit cube, or 0 if no such prime exists. M. F. Hasler
(Dec 31 2020) conjectures that a(n) > 0 for all n > 1 (and that the terms converge digitwise to the
concatenation of the largest k-digit cubes; this second, informal part is not stated). We state:
for every `n > 1` there are cubes `c 1, ..., c n`, with `c k` having exactly `k` decimal digits,
whose decimal concatenation is prime.

Conventions: `c k` has exactly `k` digits when `(Nat.digits 10 (c k)).length = k`; this excludes
the cube `0` (whose digit list is empty), which could only appear as a leading digit and so is not
part of a decimal expansion. The concatenation of `c 1, ..., c n` is `cat c n`, defined by
`cat c 0 = 0` and `cat c (k + 1) = cat c k * 10^(k + 1) + c (k + 1)`. With this definition the
largest such primes for n = 1..6 reproduce the OEIS data 0, 827, 164729, 8642164913, ...
(checked numerically).
-/

namespace OMA.S_oeis_a340115

/-- The decimal concatenation of `c 1, c 2, ..., c n`, where `c k` is meant to have `k` digits. -/
def cat (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cat c k * 10 ^ (k + 1) + c (k + 1)

theorem main :
    ∀ n : ℕ, 1 < n → ∃ c : ℕ → ℕ,
      (∀ k : ℕ, 1 ≤ k → k ≤ n → (∃ m : ℕ, c k = m ^ 3) ∧ (Nat.digits 10 (c k)).length = k) ∧
      (cat c n).Prime := by
  sorry

end OMA.S_oeis_a340115
