import Mathlib

/-!
# A357507: Fifth and seventh powers of Apéry numbers.

Source: https://oeis.org/A357507
Name: `a(n) = A005259(n)^5 * A005259(n-1)^7`, where `A005259` are the Apéry
numbers.

The Apéry numbers are
`A005259(n) = Sum_{k=0..n} (binomial(n,k)*binomial(n+k,k))^2`.

Conjecture (Peter Bala, Oct 01 2022): `a(p) == 3125 (mod p^5)` for all primes
`p >= 3`.  The same comment reports that this was checked up to `p = 251`.
It also records a second conjecture,
`a(p^r) == a(p^(r-1)) (mod p^(3*r+3))` for `r >= 2` and primes `p >= 5`, which
is not the target stated here.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition reproduces the listed terms `3125, 161958718203125,
69598400094777710760545478125`, and the congruence was checked independently
for all primes `p <= 1000`.  The body stays `sorry`; a person reviews the
translation before merging.
-/

namespace OMA.S_oeis_a357507

/-- The Apéry numbers `A005259`. -/
def apery (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k * Nat.choose (n + k) k) ^ 2

/-- `a357507 n = A005259(n)^5 * A005259(n-1)^7`. -/
def a357507 (n : ℕ) : ℕ := (apery n) ^ 5 * (apery (n - 1)) ^ 7

theorem main :
    ∀ p : ℕ, Nat.Prime p → 3 ≤ p → a357507 p ≡ 3125 [MOD (p ^ 5 : ℕ)] := by
  sorry

end OMA.S_oeis_a357507
