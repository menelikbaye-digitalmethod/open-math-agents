import Mathlib

/-!
# OEIS A179535: Sun's congruences for Sum binomial(n,k)^2 binomial(n-k,k)^2 81^k

Source: https://oeis.org/A179535
Credit: Sudharsan Rajendiran

A179535(n) = Sum_{k=0..n} binomial(n,k)^2 * binomial(n-k,k)^2 * 81^k. On Jul 17 2010 Zhi-Wei Sun
introduced this sequence and conjectured:
(1) if p is a prime with p ≡ 1, 9, 11, 19 (mod 40) and p = x^2 + 10y^2 with x, y integers, then
Sum_{k=0..p-1} a(k) ≡ 4x^2 - 2p (mod p^2);
(2) if p is a prime with p ≡ 7, 13, 23, 37 (mod 40) and 2p = x^2 + 10y^2 with x, y integers, then
Sum_{k=0..p-1} a(k) ≡ 2p - 2x^2 (mod p^2);
(3) if p is an odd prime with (-10/p) = -1, then Sum_{k=0..p-1} a(k) ≡ 0 (mod p^2);
(4) Sum_{k=0..n-1} (10k+9) a(k) ≡ 0 (mod n) for all n = 1, 2, 3, ...;
(5) Sum_{k=0..p-1} (10k+9) a(k) ≡ p(4(-2/p) + 5) (mod p^2) for any prime p > 3.

We state the conjunction of all five, with congruences over `ℤ` and the Legendre symbols written as
`jacobiSym` (which equals the Legendre symbol for odd primes).
-/

namespace OMA.S_oeis_a179535

/-- A179535(n) = Sum_{k=0..n} binomial(n,k)^2 * binomial(n-k,k)^2 * 81^k. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (n - k).choose k ^ 2 * 81 ^ k

theorem main :
    (∀ p : ℕ, p.Prime → p % 40 ∈ ({1, 9, 11, 19} : Finset ℕ) → ∀ x y : ℤ,
      (p : ℤ) = x ^ 2 + 10 * y ^ 2 →
        (∑ k ∈ Finset.range p, (a k : ℤ)) ≡ 4 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ p : ℕ, p.Prime → p % 40 ∈ ({7, 13, 23, 37} : Finset ℕ) → ∀ x y : ℤ,
      2 * (p : ℤ) = x ^ 2 + 10 * y ^ 2 →
        (∑ k ∈ Finset.range p, (a k : ℤ)) ≡ 2 * p - 2 * x ^ 2 [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym (-10) p = -1 →
      (∑ k ∈ Finset.range p, (a k : ℤ)) ≡ 0 [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ n : ℕ, 0 < n → (n : ℤ) ∣ ∑ k ∈ Finset.range n, (10 * (k : ℤ) + 9) * a k) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      (∑ k ∈ Finset.range p, (10 * (k : ℤ) + 9) * a k) ≡ p * (4 * jacobiSym (-2) p + 5)
        [ZMOD (p : ℤ) ^ 2]) := by
  sorry

end OMA.S_oeis_a179535
