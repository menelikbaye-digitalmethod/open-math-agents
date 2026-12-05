import Mathlib

/-!
# OEIS A237353: minimum of omega(g) + omega(h) over n = g + h

Source: https://oeis.org/A237353
Credit: Sudharsan Rajendiran

A237353(n) (offset 2) is the minimum value of `omega(g) + omega(h)` over all ways of writing
`n = g + h` with positive integers `g, h`, where `omega` counts distinct prime factors (A001221).
The OEIS entry conjectures that the maximum value of this sequence is 3 (it is attained, e.g.
`a(331) = 3`). It also remarks that under Goldbach's conjecture all terms with even index are at
most 2; we include this remark as an implication.

Conventions: `omega k` is `k.primeFactors.card` (so `omega 1 = 0`); `a n` is the infimum of the
nonempty set of values `omega g + omega (n - g)` for `1 ≤ g < n` (for `n ≥ 2`). The maximum value
being 3 is stated as `a n ≤ 3` for all `n ≥ 2` together with `a n = 3` for some `n ≥ 2`.
Goldbach's conjecture is written as: every even `m > 2` is a sum of two primes. The definition
reproduces the listed data (checked numerically up to 3000).
-/

namespace OMA.S_oeis_a237353

/-- The number of distinct prime factors of `k` (A001221). -/
def omega (k : ℕ) : ℕ := k.primeFactors.card

/-- A237353(n): the minimum of `omega g + omega h` over `n = g + h` with `g, h ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ g : ℕ, 1 ≤ g ∧ g < n ∧ v = omega g + omega (n - g)}

/-- Goldbach's conjecture: every even integer greater than 2 is a sum of two primes. -/
def Goldbach : Prop :=
  ∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

theorem main :
    (∀ n : ℕ, 2 ≤ n → a n ≤ 3) ∧ (∃ n : ℕ, 2 ≤ n ∧ a n = 3) ∧
    (Goldbach → ∀ n : ℕ, 2 ≤ n → Even n → a n ≤ 2) := by
  sorry

end OMA.S_oeis_a237353
