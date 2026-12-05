import Mathlib

/-!
# OEIS A319894: inversions of fourth powers under the absolute least residue modulo a prime

Source: https://oeis.org/A319894
Credit: Sudharsan Rajendiran

A319894(n) is the number of ordered pairs `(i, j)` with `0 < i < j < prime(n)/2` such that
`R(i^4, prime(n)) > R(j^4, prime(n))`, where for an odd prime `p`, `R(k, p)` is the unique integer
`r` among `0, ..., (p-1)/2` with `k ≡ r` or `k ≡ -r (mod p)`. Zhi-Wei Sun (Sep 2018) conjectured, with
`r(p)` the number of such pairs for an odd prime `p`: `r(p)` is even if `p ≡ 3 (mod 4)`;
`r(p) ≡ (p-5)/8 (mod 2)` if `p ≡ 5 (mod 8)`; and if `p ≡ 1 (mod 8)`, `r(p)` is even if and only if
2 is a quartic residue modulo `p`. We state all three parts.

Conventions: `0 < i < j < p/2` means `1 ≤ i < j ≤ (p-1)/2`; `R(k, p) = min (k % p) (p - k % p)`;
2 is a quartic residue modulo `p` if `x^4 ≡ 2 (mod p)` for some integer `x`.
-/

namespace OMA.S_oeis_a319894

/-- `R(k, p)`: the absolute least residue of `k` modulo `p`, in `0, ..., (p-1)/2` for odd `p`. -/
def R (k p : ℕ) : ℕ := min (k % p) (p - k % p)

/-- `r(p)`: the number of pairs `1 ≤ i < j ≤ (p-1)/2` with `R(i^4, p) > R(j^4, p)`. -/
def r (p : ℕ) : ℕ :=
  ((Finset.Icc 1 ((p - 1) / 2) ×ˢ Finset.Icc 1 ((p - 1) / 2)).filter
    (fun ij => ij.1 < ij.2 ∧ R (ij.2 ^ 4) p < R (ij.1 ^ 4) p)).card

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 →
    (p % 4 = 3 → r p % 2 = 0) ∧
      (p % 8 = 5 → r p % 2 = (p - 5) / 8 % 2) ∧
      (p % 8 = 1 → (r p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p])) := by
  sorry

end OMA.S_oeis_a319894
