import Mathlib

/-!
# A357506: a(n) = A005258(n)^3 * A005258(n-1).

Source: https://oeis.org/A357506
Credit: @Ciphore

Formalizes the two supercongruence conjectures of OEIS A357506 (offset 1), posed in the
entry's comments (Peter Bala, 2022):

1. `a(p) ≡ 27 (mod p^5)` for every prime `p ≥ 3`.
2. For `r ≥ 2`, `a(p^r) ≡ a(p^(r-1)) (mod p^(3*r+3))` for every prime `p ≥ 5`.

Conventions: the Apéry sequence `A005258` is
`B(n) = ∑_{k=0}^{n} binom(n,k)^2 * binom(n+k,k)` (as in the entry's Maple code), and
`a(n) = B(n)^3 * B(n-1)` for `n ≥ 1`. Both functions are total on `ℕ`; the value at `0`
is irrelevant to the conjectures, which only quantify over prime powers.
-/

namespace OMA.S_oeis_a357506

/-- The Apéry numbers `B(n) = A005258(n)`:
`B(n) = ∑_{k=0}^{n} binom(n,k)^2 * binom(n+k,k)`. -/
def aperyB (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * (n + k).choose k

/-- A357506: `a(n) = B(n)^3 * B(n-1)`, using truncated subtraction on `ℕ`. -/
def a (n : ℕ) : ℕ :=
  aperyB n ^ 3 * aperyB (n - 1)

/-- The two conjectures of the entry: `a(p) ≡ 27 (mod p^5)` for primes `p ≥ 3`, and
`a(p^r) ≡ a(p^(r-1)) (mod p^(3*r+3))` for primes `p ≥ 5` and `r ≥ 2`. -/
theorem main :
    (∀ p : ℕ, p.Prime → 3 ≤ p → a p ≡ 27 [MOD p ^ 5]) ∧
    (∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
      a (p ^ r) ≡ a (p ^ (r - 1)) [MOD p ^ (3 * r + 3)]) := by
  sorry

end OMA.S_oeis_a357506
