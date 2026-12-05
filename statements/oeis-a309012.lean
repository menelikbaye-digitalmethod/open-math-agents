import Mathlib

/-!
# OEIS A309012: inversions of i^16 mod p for 0 < i < p/2

Source: https://oeis.org/A309012
Credit: Sudharsan Rajendiran

A309012(n) is the number of ordered pairs `(i, j)` with `0 < i < j < p/2` such that
`(i^16 mod p) > (j^16 mod p)`, where `p = prime(n)` (offset 1; data 0, 0, 0, 0, 3, 3, 0, 16, ...).
Zhi-Wei Sun conjectures, for an odd prime `p` and this count `N`:
(i) if `p ≡ 1 (mod 16)` then `N` is even;
(ii) if `p ≡ 9 (mod 16)` then `N ≡ |{0 < k < p/4 : (k/p) = 1}| (mod 2)`;
(iii) if `p ≡ 3` or `5 (mod 8)` then `N ≡ ⌊(p-3)/8⌋ (mod 2)`.

Conventions: `N p` counts pairs in `range p ×ˢ range p`; `j < p/2` is `2 * j < p` and `k < p/4` is
`4 * k < p`. The Legendre symbol `(k/p)` for prime `p` is `jacobiSym k p`. Parities are compared
with `% 2`. (Checked numerically for p < 1500.)
-/

namespace OMA.S_oeis_a309012

/-- The number of pairs `0 < i < j < p/2` with `i^16 mod p > j^16 mod p`. -/
def N (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter fun q =>
    0 < q.1 ∧ q.1 < q.2 ∧ 2 * q.2 < p ∧ q.2 ^ 16 % p < q.1 ^ 16 % p).card

/-- The number of `0 < k < p/4` that are quadratic residues modulo `p`. -/
def R (p : ℕ) : ℕ :=
  ((Finset.range p).filter fun k => 0 < k ∧ 4 * k < p ∧ jacobiSym (k : ℤ) p = 1).card

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 →
    (p % 16 = 1 → N p % 2 = 0) ∧
      (p % 16 = 9 → N p % 2 = R p % 2) ∧
      (p % 8 = 3 ∨ p % 8 = 5 → N p % 2 = ((p - 3) / 8) % 2) := by
  sorry

end OMA.S_oeis_a309012
