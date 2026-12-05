import Mathlib

/-!
# OEIS A338136: Least k with (n+1)^k mod n^j a perfect power > 1

Source: https://oeis.org/A338136
Credit: Sudharsan Rajendiran

A338136(n) (offset 2; data 6, 4, 2, 3, 4, 3, 3, 7, ...) is the least `k ≥ 2` such that
`(n+1)^k mod n^j` is a perfect power `> 1` for some `j ≥ 2` with `n^j < (n+1)^k`. The entry notes
that `a(n) ≤ n - 2` for `n ≥ 4`, because `(n+1)^(n-2) ≡ (n-1)^2 (mod n^2)`. Chai Wah Wu conjectured
(Oct 13 2020): (I) if `n ≠ 7` is a safe prime (A005385), then `a(n) = n - 2`; (II) if `n ≠ 22`,
`n ≠ 1822` and `n + 1` is a safe prime, then `a(n) = n - 2`. We state both, as a conjunction.

Conventions: a perfect power is a number `b^e` with `b, e` natural numbers and `e ≥ 2` (together
with `> 1` this means `b ≥ 2`). A safe prime is a prime `p` such that `(p - 1)/2` is prime (A005385:
5, 7, 11, 23, ...). `a n` is the `sInf` of the set of admissible `k`, which is nonempty for `n ≥ 4`
by the remark above (all `n` occurring in the conjectures are `≥ 4`).
-/

namespace OMA.S_oeis_a338136

/-- `m` is a perfect power `b^e` with `e ≥ 2`. -/
def IsPerfPow (m : ℕ) : Prop := ∃ b e : ℕ, 2 ≤ e ∧ m = b ^ e

/-- `p` is a safe prime: `p` and `(p - 1)/2` are prime. -/
def SafePrime (p : ℕ) : Prop := p.Prime ∧ ((p - 1) / 2).Prime

/-- A338136(n): the least `k ≥ 2` such that `(n+1)^k mod n^j` is a perfect power `> 1` for some
`j ≥ 2` with `n^j < (n+1)^k`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ ∃ j : ℕ, 2 ≤ j ∧ n ^ j < (n + 1) ^ k ∧
    1 < (n + 1) ^ k % n ^ j ∧ IsPerfPow ((n + 1) ^ k % n ^ j)}

theorem main :
    (∀ n : ℕ, SafePrime n → n ≠ 7 → a n = n - 2) ∧
    (∀ n : ℕ, SafePrime (n + 1) → n ≠ 22 → n ≠ 1822 → a n = n - 2) := by
  sorry

end OMA.S_oeis_a338136
