import Mathlib

/-!
# OEIS A319903: inversions of eighth powers modulo a prime

Source: https://oeis.org/A319903
Credit: Sudharsan Rajendiran

A319903(n) is the number of ordered pairs `(i, j)` with `0 < i < j < prime(n)/2` such that
`(i^8 mod prime(n)) > (j^8 mod prime(n))`. Zhi-Wei Sun (Sep/Oct 2018) conjectured, for an odd prime `p`:

Conjecture 1, with `N` the number of such pairs: if `p ≡ 1 (mod 8)` then `2 ∣ N` iff `2` is a quartic
residue modulo `p`; if `p ≡ 3 (mod 8)` then `N` is even; if `p ≡ 5 (mod 8)` then `N ≡ (p-5)/8 (mod 2)`;
if `p ≡ 7 (mod 8)` then `N ≡ (h(-p)+1)/2 (mod 2)`, where `h(-p)` is the class number of `Q(sqrt(-p))`.

Conjecture 2, with `N'` the number of pairs `0 < i < j < p/2` with `R(i^8, p) > R(j^8, p)`, where
`R(k, p)` is the unique `r ∈ {0, ..., (p-1)/2}` with `k ≡ r` or `k ≡ -r (mod p)`: if `p ≡ 9 (mod 16)`
then `2 ∣ N'` iff `2` is a quartic residue modulo `p`; otherwise `N' ≡ floor((p+1)/8) (mod 2)`.

We state both conjectures as one conjunction.

Conventions: `0 < i < j < p/2` means `1 ≤ i < j ≤ (p-1)/2`. `2` is a quartic residue modulo `p` means
`∃ x : ℤ, x^4 ≡ 2 (mod p)`. For a prime `p ≡ 7 (mod 8)` the discriminant `-p` is fundamental, so
`h(-p)` equals the number of reduced binary quadratic forms `a x^2 + b x y + c y^2` of discriminant
`b^2 - 4ac = -p` (all primitive since `p` is prime), i.e. integer triples with `|b| ≤ a ≤ c` and
`b ≥ 0` whenever `|b| = a` or `a = c`; we use this count (as in the merged statement for A319882).
-/

namespace OMA.S_oeis_a319903

/-- `N(p)`: the number of pairs `1 ≤ i < j ≤ (p-1)/2` with `i^8 mod p > j^8 mod p`. -/
def N (p : ℕ) : ℕ :=
  ((Finset.Icc 1 ((p - 1) / 2) ×ˢ Finset.Icc 1 ((p - 1) / 2)).filter
    (fun ij => ij.1 < ij.2 ∧ ij.2 ^ 8 % p < ij.1 ^ 8 % p)).card

/-- `R(k, p)`: the absolute least residue of `k` modulo `p`, in `0, ..., (p-1)/2` for odd `p`. -/
def R (k p : ℕ) : ℕ := min (k % p) (p - k % p)

/-- `N'(p)`: the number of pairs `1 ≤ i < j ≤ (p-1)/2` with `R(i^8, p) > R(j^8, p)`. -/
def N' (p : ℕ) : ℕ :=
  ((Finset.Icc 1 ((p - 1) / 2) ×ˢ Finset.Icc 1 ((p - 1) / 2)).filter
    (fun ij => ij.1 < ij.2 ∧ R (ij.2 ^ 8) p < R (ij.1 ^ 8) p)).card

/-- The number of reduced binary quadratic forms of discriminant `-p`; for a prime `p ≡ 7 (mod 8)`
this is the class number `h(-p)` of `Q(sqrt(-p))`. -/
noncomputable def h (p : ℕ) : ℕ :=
  Set.ncard {f : ℤ × ℤ × ℤ | f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(p : ℤ) ∧ |f.2.1| ≤ f.1 ∧
    f.1 ≤ f.2.2 ∧ (f.2.1 < 0 → |f.2.1| ≠ f.1 ∧ f.1 ≠ f.2.2)}

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 →
    ((p % 8 = 1 → (N p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p])) ∧
      (p % 8 = 3 → N p % 2 = 0) ∧
      (p % 8 = 5 → N p % 2 = (p - 5) / 8 % 2) ∧
      (p % 8 = 7 → N p % 2 = (h p + 1) / 2 % 2)) ∧
    ((p % 16 = 9 → (N' p % 2 = 0 ↔ ∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p])) ∧
      (p % 16 ≠ 9 → N' p % 2 = (p + 1) / 8 % 2)) := by
  sorry

end OMA.S_oeis_a319903
