import Mathlib

/-!
# OEIS A329073: Sun's sums with T_k(4,1) T_k(1,-1)^2 and powers of -50 and -6

Source: https://oeis.org/A329073
Credit: Sudharsan Rajendiran

A329073(n) (offset 1) is `a(n) = (1/n) Sum_{k=0..n-1} (40k+13) (-1)^k 50^(n-1-k) T_k(4,1) T_k(1,-1)^2`,
where `T_k(b,c)` is the coefficient of `x^k` in `(x^2 + b x + c)^k`. Zhi-Wei Sun conjectured
(Nov 03 2019) the following, all stated here as one conjunction (Leg is the Legendre symbol):

Conjecture 1 (i): `a(n)` is a positive integer for each `n > 0`, and `a(n)` is odd if and only if
`n` is a power of two; moreover `Sum_{k≥0} ((40k+13)/(-50)^k) T_k(4,1) T_k(1,-1)^2 = 55 sqrt(15)/(9 pi)`.
Conjecture 1 (ii): for any prime `p > 5`,
`Sum_{k=0..p-1} ((40k+13)/(-50)^k) T_k(4,1) T_k(1,-1)^2 ≡ (p/3)(12 + 5 Leg(3/p) + 22 Leg(p/15)) (mod p^2)`;
and for `S(p) = Sum_{k=0..p-1} T_k(4,1) T_k(1,-1)^2/(-50)^k`: if `Leg(-5/p) = -1` then
`S(p) ≡ 0 (mod p^2)`; if `p ≡ 1, 9 (mod 20)` and `p = x^2 + 5y^2` then `S(p) ≡ 4x^2 - 2p (mod p^2)`;
if `p ≡ 3, 7 (mod 20)` and `2p = x^2 + 5y^2` then `S(p) ≡ 2x^2 - 2p (mod p^2)`.
Conjecture 2 (i): for any `n > 0`, `b(n) = (1/n) Sum_{k=0..n-1} (40k+27) (-6)^(n-1-k) T_k(4,1) T_k(1,-1)^2`
is an integer, and `b(n)` is odd if and only if `n` is a power of two.
Conjecture 2 (ii): for any prime `p > 3`,
`Sum_{k=0..p-1} ((40k+27)/(-6)^k) T_k(4,1) T_k(1,-1)^2 ≡ (p/9)(55 Leg(-5/p) + 198 Leg(3/p) - 10) (mod p^2)`;
and for `T(p) = Sum_{k=0..p-1} T_k(4,1) T_k(1,-1)^2/(-6)^k`: if `Leg(-5/p) = -1` then
`T(p) ≡ 0 (mod p^2)`; if `p ≡ 1, 9 (mod 20)` and `p = x^2 + 5y^2` then
`T(p) ≡ Leg(p/3)(4x^2 - 2p) (mod p^2)`; if `p ≡ 3, 7 (mod 20)` and `2p = x^2 + 5y^2` then
`T(p) ≡ Leg(p/3)(2p - 2x^2) (mod p^2)`.

Conventions: `T k b c` is `Polynomial.coeff ((X^2 + C b * X + C c)^k) k` over `ℤ`; the sums are
computed in `ℚ` (the series in `ℝ`, as a `HasSum`). Legendre symbols `(a/p)` for odd primes `p`
and the symbol `(p/15)` are written with `jacobiSym` (which equals the Legendre symbol for prime
moduli; `(p/15)` is the Jacobi symbol modulo 15). A congruence `u ≡ v (mod p^2)` between
rationals means `u - v = p^2 r` for a rational `r` whose denominator is coprime to `p`;
`x, y` range over integers.
-/

namespace OMA.S_oeis_a329073

open Polynomial in
/-- `T_k(b,c)`: the coefficient of `x^k` in `(x^2 + b x + c)^k`. -/
noncomputable def T (k : ℕ) (b c : ℤ) : ℤ := ((X ^ 2 + C b * X + C c) ^ k).coeff k

/-- The common factor `T_k(4,1) T_k(1,-1)^2`. -/
noncomputable def U (k : ℕ) : ℤ := T k 4 1 * T k 1 (-1) ^ 2

/-- A329073(n), computed in `ℚ`. -/
noncomputable def a (n : ℕ) : ℚ :=
  (1 / (n : ℚ)) * ∑ k ∈ Finset.range n,
    (40 * (k : ℚ) + 13) * (-1) ^ k * 50 ^ (n - 1 - k) * (U k : ℚ)

/-- Sun's companion `b(n)`, computed in `ℚ`. -/
noncomputable def b (n : ℕ) : ℚ :=
  (1 / (n : ℚ)) * ∑ k ∈ Finset.range n,
    (40 * (k : ℚ) + 27) * (-6) ^ (n - 1 - k) * (U k : ℚ)

/-- Congruence of rationals modulo `p^2`: `u - v = p^2 r` with the denominator of `r` coprime
to `p`. -/
def CongSq (u v : ℚ) (p : ℕ) : Prop :=
  ∃ r : ℚ, u - v = (p : ℚ) ^ 2 * r ∧ Nat.Coprime r.den p

/-- The truncated sum `Sum_{k=0..p-1} ((α k + β)/q^k) U(k)`. -/
noncomputable def S1 (α β q : ℚ) (p : ℕ) : ℚ :=
  ∑ k ∈ Finset.range p, (α * (k : ℚ) + β) / q ^ k * (U k : ℚ)

/-- The truncated sum `Sum_{k=0..p-1} U(k)/q^k`. -/
noncomputable def S0 (q : ℚ) (p : ℕ) : ℚ :=
  ∑ k ∈ Finset.range p, (U k : ℚ) / q ^ k

theorem main :
    -- Conjecture 1 (i)
    (∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ a n = m) ∧
    (∀ n : ℕ, 0 < n → ∀ m : ℤ, a n = m → (Odd m ↔ ∃ j : ℕ, n = 2 ^ j)) ∧
    HasSum (fun k : ℕ => (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (U k : ℝ))
      (55 * Real.sqrt 15 / (9 * Real.pi)) ∧
    -- Conjecture 1 (ii)
    (∀ p : ℕ, p.Prime → 5 < p →
      CongSq (S1 40 13 (-50) p)
        ((p : ℚ) / 3 * (12 + 5 * (jacobiSym 3 p : ℚ) + 22 * (jacobiSym p 15 : ℚ))) p ∧
      (jacobiSym (-5) p = -1 → CongSq (S0 (-50) p) 0 p) ∧
      (∀ x y : ℤ, (p % 20 = 1 ∨ p % 20 = 9) → (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
        CongSq (S0 (-50) p) (4 * (x : ℚ) ^ 2 - 2 * p) p) ∧
      (∀ x y : ℤ, (p % 20 = 3 ∨ p % 20 = 7) → 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
        CongSq (S0 (-50) p) (2 * (x : ℚ) ^ 2 - 2 * p) p)) ∧
    -- Conjecture 2 (i)
    (∀ n : ℕ, 0 < n → ∃ m : ℤ, b n = m) ∧
    (∀ n : ℕ, 0 < n → ∀ m : ℤ, b n = m → (Odd m ↔ ∃ j : ℕ, n = 2 ^ j)) ∧
    -- Conjecture 2 (ii)
    (∀ p : ℕ, p.Prime → 3 < p →
      CongSq (S1 40 27 (-6) p)
        ((p : ℚ) / 9 * (55 * (jacobiSym (-5) p : ℚ) + 198 * (jacobiSym 3 p : ℚ) - 10)) p ∧
      (jacobiSym (-5) p = -1 → CongSq (S0 (-6) p) 0 p) ∧
      (∀ x y : ℤ, (p % 20 = 1 ∨ p % 20 = 9) → (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
        CongSq (S0 (-6) p) ((jacobiSym p 3 : ℚ) * (4 * (x : ℚ) ^ 2 - 2 * p)) p) ∧
      (∀ x y : ℤ, (p % 20 = 3 ∨ p % 20 = 7) → 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
        CongSq (S0 (-6) p) ((jacobiSym p 3 : ℚ) * (2 * p - 2 * (x : ℚ) ^ 2)) p)) := by
  sorry

end OMA.S_oeis_a329073
