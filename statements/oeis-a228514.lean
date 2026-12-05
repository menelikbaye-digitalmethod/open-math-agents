import Mathlib

/-!
# OEIS A228514: Hankel-type determinants of Sum_k C(n,k)^2 C(2k,k+1) modulo p

Source: https://oeis.org/A228514
Credit: Sudharsan Rajendiran

A228514(n) = `Sum_{k=0..n} binomial(n,k)^2 binomial(2k,k+1)` (offset 0). Zhi-Wei Sun conjectured
(Aug 2013) that for every prime `p > 3`:
(i) `A(p) = det[a(i+j)]_{0 ≤ i,j ≤ p-1} ≡ 0 (mod p^2)`;
(ii) `B(p) = det[a(i+j)]_{1 ≤ i,j ≤ p-1}` satisfies `B(p) ≡ (-1)^((p-1)/2) (mod p)` if
`p ≡ 1 (mod 3)`, and `B(p) ≡ 0 (mod p)` if `p ≡ 2 (mod 3)`.
We state all three congruences as a conjunction, for all primes `p > 3`.

Conventions: determinants are of integer matrices; the `(p-1) X (p-1)` matrix for `B(p)` is indexed
by `Fin (p - 1)` with index `i` standing for `i + 1`.
-/

namespace OMA.S_oeis_a228514

/-- A228514(n) = Sum_{k=0..n} binomial(n,k)^2 binomial(2k,k+1). -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), ((n.choose k) ^ 2 * (2 * k).choose (k + 1) : ℕ)

/-- `A(p) = det[a(i+j)]_{0 ≤ i,j ≤ p-1}`. -/
def detA (p : ℕ) : ℤ := (Matrix.of fun i j : Fin p => a ((i : ℕ) + (j : ℕ))).det

/-- `B(p) = det[a(i+j)]_{1 ≤ i,j ≤ p-1}`. -/
def detB (p : ℕ) : ℤ := (Matrix.of fun i j : Fin (p - 1) => a (((i : ℕ) + 1) + ((j : ℕ) + 1))).det

theorem main :
    ∀ p : ℕ, p.Prime → 3 < p →
      ((p : ℤ) ^ 2 ∣ detA p) ∧
      (p % 3 = 1 → detB p ≡ (-1) ^ ((p - 1) / 2) [ZMOD p]) ∧
      (p % 3 = 2 → (p : ℤ) ∣ detB p) := by
  sorry

end OMA.S_oeis_a228514
