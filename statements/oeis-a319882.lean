import Mathlib

/-!
# OEIS A319882: inversions of fourth powers modulo a prime

Source: https://oeis.org/A319882
Credit: Sudharsan Rajendiran

A319882(n) is the number of ordered pairs `(i, j)` with `0 < i < j < prime(n)/2` such that
`(i^4 mod prime(n)) > (j^4 mod prime(n))`. Zhi-Wei Sun (Sep 2018) conjectured: for any odd prime `p`,
with `t(p)` the number of such pairs, if `p` is not congruent to 7 modulo 8 then
`t(p) ≡ floor((p-1)/8) (mod 2)`, and if `p ≡ 7 (mod 8)` then `t(p) ≡ (p+1)/8 + (h(-p)+1)/2 (mod 2)`,
where `h(-p)` is the class number of the imaginary quadratic field `Q(sqrt(-p))`. We state both parts.

Conventions: `0 < i < j < p/2` means `1 ≤ i < j ≤ (p-1)/2`. For a prime `p ≡ 7 (mod 8)` the
discriminant `-p` is fundamental, so `h(-p)` equals the number of reduced binary quadratic forms
`a x^2 + b x y + c y^2` of discriminant `b^2 - 4ac = -p` (all primitive since `p` is prime), i.e.
integer triples with `|b| ≤ a ≤ c` and `b ≥ 0` whenever `|b| = a` or `a = c`; we use this count
(which is odd, so `(h(-p)+1)/2` is an integer).
-/

namespace OMA.S_oeis_a319882

/-- `t(p)`: the number of pairs `1 ≤ i < j ≤ (p-1)/2` with `i^4 mod p > j^4 mod p`. -/
def t (p : ℕ) : ℕ :=
  ((Finset.Icc 1 ((p - 1) / 2) ×ˢ Finset.Icc 1 ((p - 1) / 2)).filter
    (fun ij => ij.1 < ij.2 ∧ ij.2 ^ 4 % p < ij.1 ^ 4 % p)).card

/-- The number of reduced binary quadratic forms of discriminant `-p`; for a prime `p ≡ 7 (mod 8)`
this is the class number `h(-p)` of `Q(sqrt(-p))`. -/
noncomputable def h (p : ℕ) : ℕ :=
  Set.ncard {f : ℤ × ℤ × ℤ | f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(p : ℤ) ∧ |f.2.1| ≤ f.1 ∧
    f.1 ≤ f.2.2 ∧ (f.2.1 < 0 → |f.2.1| ≠ f.1 ∧ f.1 ≠ f.2.2)}

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 →
    (p % 8 ≠ 7 → t p % 2 = (p - 1) / 8 % 2) ∧
      (p % 8 = 7 → t p % 2 = ((p + 1) / 8 + (h p + 1) / 2) % 2) := by
  sorry

end OMA.S_oeis_a319882
