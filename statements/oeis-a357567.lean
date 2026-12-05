import Mathlib

/-!
# OEIS A357567: a(n) = 5*A005259(n) - 14*A005258(n), supercongruences

Source: https://oeis.org/A357567
Credit: Sudharsan Rajendiran

A357567 (offset 0) is `a(n) = 5*A005259(n) - 14*A005258(n)`, where
`A005259(n) = Sum_{k=0..n} binomial(n,k)^2 binomial(n+k,k)^2` and
`A005258(n) = Sum_{k=0..n} binomial(n,k)^2 binomial(n+k,k)` are the Apéry numbers. The entry
(Peter Bala, Oct 2022) conjectures:
1) `a(p) ≡ a(1) (mod p^5)` for all primes `p ≥ 5`;
2) for `r ≥ 2`, `a(p^r) ≡ a(p^(r-1)) (mod p^(3r+3))` for all primes `p ≥ 5`;
3) the sequence `u(n) = 3^42 * A005259(n)^25 - 5^25 * A005258(n)^42` (`n ≥ 1`) also satisfies the
congruences in 1) and 2);
4) `u(n) ≡ 0 (mod n^5)` for integers `n` of the form `3^i * 5^j` (A003593).
We state all four as a conjunction (in `ℤ`).
-/

namespace OMA.S_oeis_a357567

/-- Apéry numbers A005259. -/
def A005259 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ) ^ 2 * ((n + k).choose k) ^ 2)

/-- Apéry numbers A005258. -/
def A005258 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ) ^ 2 * ((n + k).choose k))

/-- A357567(n). -/
def a (n : ℕ) : ℤ := 5 * A005259 n - 14 * A005258 n

/-- Bala's companion sequence `u(n) = 3^42 A005259(n)^25 - 5^25 A005258(n)^42`. -/
def u (n : ℕ) : ℤ := 3 ^ 42 * A005259 n ^ 25 - 5 ^ 25 * A005258 n ^ 42

/-- The congruences of conjectures 1) and 2) for a sequence `f`. -/
def Cong (f : ℕ → ℤ) : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → f p ≡ f 1 [ZMOD (p : ℤ) ^ 5]) ∧
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ r : ℕ, 2 ≤ r →
      f (p ^ r) ≡ f (p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r + 3)]

theorem main : Cong a ∧ Cong u ∧
    ∀ i j : ℕ, u (3 ^ i * 5 ^ j) ≡ 0 [ZMOD ((3 ^ i * 5 ^ j : ℕ) : ℤ) ^ 5] := by
  sorry

end OMA.S_oeis_a357567
