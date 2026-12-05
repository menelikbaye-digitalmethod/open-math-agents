import Mathlib

/-!
# A383274: a(n) = Sum_{i,j = 0..n} C(n, i)^2*C(n, j)^2*C(i+j, i)*2^(i+j).

Source: https://oeis.org/A383274
Credit: @JeremyDevs

Formalizes Conjecture 1 recorded in the COMMENTS section of OEIS A383274 (Zhi-Wei Sun,
Apr 26 2025): Let S(p) = Sum_{0<k<p} a(k) with p a prime.
If p == 1,9 (mod 20) with p = x^2 + 5*y^2, then S(p) == 4*x^2-2*p (mod p^2).
If p == 3,7 (mod 20) with 2*p = x^2 + 5*y^2, then S(p) == 2*x^2 - 2*p (mod p^2).
If p == 11, 13, 17, 19 (mod 20), then S(p) == 0 (mod p^2).
Note: the conjecture as printed appears to be FALSE: with the printed range 0 < k < p
(which excludes the term a(0) = 1), the third case fails already at p = 11, where
S(11) = a(1) + ... + a(10) is congruent to 120 = -1, not 0, modulo 11^2 = 121. (The sum from
k = 0 would give 0 modulo 121, so the printed range is probably a typo.) The theorem states
the conjecture as printed, so the expected resolution is a disproof.

Conventions:
* The sequence has offset 0, as in the OEIS; it is rendered through its name, with `Nat.choose`
  binomial coefficients and natural number values. This reproduces the listed data
  1, 13, 441, 20629, 1119361, ...
* S(p) is the sum of a(k) over the natural numbers k with 0 < k < p (`Finset.Ioo 0 p`).
* The three cases are stated as a conjunction for every prime p, as congruences in `ℤ`
  (`Int.ModEq`) with integer x, y. The phrase "with p = x^2 + 5*y^2" is read as: for all
  integers x, y with p = x^2 + 5*y^2 (for such primes x^2 is determined by p, so this agrees
  with the existential reading whenever such x, y exist); the second case likewise with
  2*p = x^2 + 5*y^2. Residues of p modulo 20 are `p % 20`.
-/

namespace OMA.S_oeis_a383274

/-- A383274(n). -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (n.choose i) ^ 2 * (n.choose j) ^ 2 * (i + j).choose i * 2 ^ (i + j)

/-- S(p) = Sum_{0<k<p} a(k). -/
def S (p : ℕ) : ℕ := ∑ k ∈ Finset.Ioo 0 p, a k

/-- Conjecture 1 of the entry, as printed. -/
theorem main : ∀ p : ℕ, p.Prime →
    ((p % 20 = 1 ∨ p % 20 = 9) → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      (S p : ℤ) ≡ 4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]) ∧
    ((p % 20 = 3 ∨ p % 20 = 7) → ∀ x y : ℤ, 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2 →
      (S p : ℤ) ≡ 2 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2]) ∧
    ((p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) →
      (S p : ℤ) ≡ 0 [ZMOD (p : ℤ) ^ 2]) := by
  sorry

end OMA.S_oeis_a383274
