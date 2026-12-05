import Mathlib

/-!
# Bala's pair of supercongruences for A376465

Source: https://oeis.org/A376465
Conjecture: Peter Bala (Sep 25 2024)

A376465 is a(n) = Sum_{k = 0..n} binomial(n, k)^2 binomial(n+k, k)^2 A108625(n-1, k), where
A108625(m, k) = Sum_{i = 0..k} binomial(m, i)^2 binomial(m+k-i, k-i). Bala conjectures that the
sequence satisfies the same pair of supercongruences as the Apéry numbers: for every prime
p >= 5 and all positive integers n and r,
a(n p^r) == a(n p^(r-1)) (mod p^(3r)) and a(n p^r - 1) == a(n p^(r-1) - 1) (mod p^(3r)).

At `n = 0` the factor `A108625(-1, 0) = 1` is `T 0 0 = 1`, with the same value. The definitions
follow the Apache-2.0 formalization of Wentao Li (github.com/VictorLiwentao/fc-palomar-proofs,
`OeisA376465`).
-/

namespace OMA.S_oeis_a376465

/-- A108625: `T(m, k) = Σ_{i=0}^{k} C(m,i)^2 C(m+k-i, k-i)`. -/
def T (m k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), m.choose i ^ 2 * (m + k - i).choose (k - i)

/-- A376465: `a(n) = Σ_{k=0}^{n} C(n,k)^2 C(n+k,k)^2 T(n-1, k)`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (n + k).choose k ^ 2 * T (n - 1) k

/-- **Bala's conjecture**: both supercongruences hold for every prime `p ≥ 5` and all
`n, r ≥ 1`. -/
theorem main :
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 0 < n → 0 < r →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] ∧
        a (n * p ^ r - 1) ≡ a (n * p ^ (r - 1) - 1) [MOD p ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a376465
