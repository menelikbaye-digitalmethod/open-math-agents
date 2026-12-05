import Mathlib

/-!
# OEIS A228511: a(n) = Sum_{k=0..n} binomial(n,k)^2 4^k C(k)

Source: https://oeis.org/A228511
Credit: Sudharsan Rajendiran

A228511(n) is `Sum_{k=0..n} binomial(n,k)^2 * 4^k * A000108(k)`, where A000108 are the Catalan
numbers. Zhi-Wei Sun conjectured (Aug 2013), for any odd prime `p`:
(i) the `p X p` Hankel determinant `A(p) = det(a(i+j))_{0 ≤ i,j ≤ p-1}` satisfies
`A(p) ≡ (-1)^((p-1)/2) (mod p)`;
(ii) the `p X p` determinant `B(p) = det(b(i+j))_{0 ≤ i,j ≤ p-1}` is congruent modulo `p` to the
Legendre symbol `(p/3)`, where `b(n)` is either `Sum_{k=0..n} binomial(n,k)^2 binomial(2k,k) 4^k` or
`Sum_{k=0..n} binomial(n,k)^2 binomial(2k,k) (-2)^(n-k)`.
We state all three congruences as a conjunction.

Conventions: determinants are taken over `ℤ` with rows and columns indexed by `Fin p`; the Catalan
numbers are Mathlib's `catalan`; the Legendre symbol `(p/3)` is `legendreSym 3 p`; congruences are
`Int.ModEq p`.
-/

namespace OMA.S_oeis_a228511

/-- A228511(n) = `Sum_{k=0..n} binomial(n,k)^2 * 4^k * catalan k`. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ) ^ 2 * 4 ^ k * catalan k)

/-- First variant: `b(n) = Sum_{k=0..n} binomial(n,k)^2 binomial(2k,k) 4^k`. -/
def b₁ (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ) ^ 2 * (2 * k).choose k * 4 ^ k)

/-- Second variant: `b(n) = Sum_{k=0..n} binomial(n,k)^2 binomial(2k,k) (-2)^(n-k)`. -/
def b₂ (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℤ) ^ 2 * (2 * k).choose k * (-2) ^ (n - k))

/-- The `p X p` Hankel determinant `det(f(i+j))_{0 ≤ i,j ≤ p-1}` over `ℤ`. -/
def hankelDet (f : ℕ → ℤ) (p : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin p => f (i.val + j.val)).det

theorem main :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      hankelDet a p ≡ (-1) ^ ((p - 1) / 2) [ZMOD p] ∧
        hankelDet b₁ p ≡ legendreSym 3 p [ZMOD p] ∧
        hankelDet b₂ p ≡ legendreSym 3 p [ZMOD p] := by
  sorry

end OMA.S_oeis_a228511
