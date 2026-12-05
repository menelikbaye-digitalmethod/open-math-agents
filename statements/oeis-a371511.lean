import Mathlib

/-!
# OEIS A371511: smallest prime with all base-n digits except n-1

Source: https://oeis.org/A371511
Credit: Sudharsan Rajendiran

A371511(n) (for `n ≥ 3`) is the smallest prime whose base-`n` representation contains each of the
digits `0, 1, ..., n-2` at least once and does not contain the digit `n-1`. Chai Wah Wu (April 2024)
conjectures that for `n > 3`, `a(n)` has base-`n` digit sum `2 + (n-2)(n-1)/2` if `n ≡ 3 (mod 4)`
and `1 + (n-2)(n-1)/2` otherwise.

Conventions: base-`n` digits are `Nat.digits n`; `a n` is the `sInf` of the set of such primes
(the claim forces this set to be nonempty, since `Nat.digits n 0 = []` has digit sum `0`). The
digit sum is `(Nat.digits n (a n)).sum`, and `(n-2)(n-1)/2` is an exact natural-number quotient.
-/

namespace OMA.S_oeis_a371511

/-- A371511(n): the smallest prime whose base-`n` digits include every `d ≤ n - 2` but not `n - 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ (∀ d < n - 1, d ∈ Nat.digits n p) ∧ n - 1 ∉ Nat.digits n p}

theorem main : ∀ n : ℕ, 3 < n →
    (Nat.digits n (a n)).sum =
      if n % 4 = 3 then 2 + (n - 2) * (n - 1) / 2 else 1 + (n - 2) * (n - 1) / 2 := by
  sorry

end OMA.S_oeis_a371511
