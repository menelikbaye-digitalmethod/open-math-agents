import Mathlib

/-!
# OEIS A179536: a(n) = Sum_{k=0..n} C(n,k)^2 C(n-k,k)^2 (-324)^k

Source: https://oeis.org/A179536
Credit: Sudharsan Rajendiran

A179536(n) = `Sum_{k=0..n} binomial(n,k)^2 * binomial(n-k,k)^2 * (-324)^k`. Zhi-Wei Sun conjectured
(Jul 17 2010), with `S(p) = Sum_{k=0..p-1} a(k)`:
1. if `p` is an odd prime with `(p/13) = (-1/p) = 1` and `p = x^2 + 13y^2`, then
   `S(p) ≡ 4x^2 - 2p (mod p^2)`;
2. if `p` is an odd prime with `(p/13) = (-1/p) = -1` and `2p = x^2 + 13y^2`, then
   `S(p) ≡ 2x^2 - 2p (mod p^2)`;
3. if `p > 3` is a prime with `(p/13) = -(-1/p)`, then `S(p) ≡ 0 (mod p^2)`;
4. `Sum_{k=0..n-1} (260k + 237) a(k) ≡ 0 (mod n)` for all `n ≥ 1`;
5. `Sum_{k=0..p-1} (260k + 237) a(k) ≡ p (130 (-1/p) + 107) (mod p^2)` for any prime `p > 3`.
We state all five as a conjunction.

Conventions: `(p/13)` is `jacobiSym p 13` and `(-1/p)` is `jacobiSym (-1) p` (Legendre symbols for
prime moduli); `x, y` range over `ℤ`; congruences are `Int.ModEq`.
-/

namespace OMA.S_oeis_a179536

/-- A179536(n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n k : ℤ) ^ 2 * (Nat.choose (n - k) k : ℤ) ^ 2 * (-324) ^ k

/-- `S(p) = Sum_{k=0..p-1} a(k)`. -/
def S (p : ℕ) : ℤ := ∑ k ∈ Finset.range p, a k

/-- `Sum_{k=0..n-1} (260k + 237) a(k)`. -/
def T (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, (260 * (k : ℤ) + 237) * a k

theorem main :
    (∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym p 13 = 1 → jacobiSym (-1) p = 1 →
      ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 13 * y ^ 2 → S p ≡ 4 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → jacobiSym p 13 = -1 → jacobiSym (-1) p = -1 →
      ∀ x y : ℤ, 2 * (p : ℤ) = x ^ 2 + 13 * y ^ 2 → S p ≡ 2 * x ^ 2 - 2 * p [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ p : ℕ, p.Prime → 3 < p → jacobiSym p 13 = -jacobiSym (-1) p →
      S p ≡ 0 [ZMOD (p : ℤ) ^ 2]) ∧
    (∀ n : ℕ, 1 ≤ n → T n ≡ 0 [ZMOD (n : ℤ)]) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      T p ≡ p * (130 * jacobiSym (-1) p + 107) [ZMOD (p : ℤ) ^ 2]) := by
  sorry

end OMA.S_oeis_a179536
