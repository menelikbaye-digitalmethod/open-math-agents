import Mathlib

/-!
# OEIS A329475: a(n) = Sum_{k=0..n} C(n,k)^2 T(k) T(n-k), T = central trinomial coefficients

Source: https://oeis.org/A329475
Credit: Sudharsan Rajendiran

A329475(n) = `Sum_{k=0..n} C(n,k)^2 T(k) T(n-k)` (offset 0; data 1, 2, 10, 68, 586, ...), where
`T(k)` (A002426) is the coefficient of `x^k` in `(x^2 + x + 1)^k`. Zhi-Wei Sun (arXiv:1911.05456,
2019) conjectured: let `p` be an odd prime and `S = Sum_{k=0..p-1} a(k)/(-4)^k`. If `p ≡ 1 (mod 12)`
and `p = x^2 + 9y^2` with integers `x, y`, then `S ≡ 4x^2 - 2p (mod p^2)`. If `p ≡ 5 (mod 12)` and
`p = x^2 + y^2` with `x ≡ y (mod 3)`, then `S ≡ 4xy (mod p^2)`. If `p ≡ 3 (mod 4)`, then
`S ≡ 0 (mod p^2)`. We state all three cases, as a conjunction.

Conventions: `S` is evaluated in `ZMod (p^2)`, where `(-4)^k` is a unit since `p` is odd, so
`((-4)^k)⁻¹` is its genuine inverse and the congruence of the rational number `S` modulo `p^2` is
equality in `ZMod (p^2)`. `T k` is the coefficient of `X^k` in `(X^2 + X + 1)^k` in `ℤ[X]`.
-/

namespace OMA.S_oeis_a329475

/-- The central trinomial coefficient A002426(k): the coefficient of `x^k` in `(x^2 + x + 1)^k`. -/
noncomputable def T (k : ℕ) : ℤ := ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ^ k).coeff k

/-- A329475(n) = Sum_{k=0..n} C(n,k)^2 T(k) T(n-k). -/
noncomputable def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ)) ^ 2 * T k * T (n - k)

/-- `S = Sum_{k=0..p-1} a(k)/(-4)^k` computed in `ZMod (p^2)`. -/
noncomputable def S (p : ℕ) : ZMod (p ^ 2) :=
  ∑ k ∈ Finset.range p, (a k : ZMod (p ^ 2)) * ((-4 : ZMod (p ^ 2)) ^ k)⁻¹

theorem main :
    (∀ p : ℕ, p.Prime → p % 12 = 1 → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 9 * y ^ 2 →
      S p = ((4 * x ^ 2 - 2 * p : ℤ) : ZMod (p ^ 2))) ∧
    (∀ p : ℕ, p.Prime → p % 12 = 5 → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2 → x ≡ y [ZMOD 3] →
      S p = ((4 * x * y : ℤ) : ZMod (p ^ 2))) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 3 → S p = 0) := by
  sorry

end OMA.S_oeis_a329475
