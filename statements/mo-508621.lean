import Mathlib

/-!
# Primes of the form x^2+ny^2 when the class group is C2 x C4

Source: https://mathoverflow.net/questions/508621
Credit: @zarnab222-dev

Conjecture 1 of the asker: if q, r are 5 mod 8, q = a^2+b^2, r = c^2+d^2 with a+bi, c+di primary and
h(-qr) = 8, then p = x^2+qry^2 if and only if q, r and (a+bi)(c+di) are quadratic residues mod p.
This states the asker's own worked example q = 5, r = 13, where (a+bi)(c+di) = (-1+2i)(3+2i) = -7+4i,
for the primes p < 500 with p not dividing 2qr = 130. The residue condition on -7+4i is read in
ZMod p: there is a square root s of -1 mod p such that -7+4s is a square (for p = 1 mod 4 the two
square roots of -1 give the same answer; for p = 3 mod 4 there is none, and then p is not of the
form x^2+65y^2 either). Squares are taken in ZMod p (IsSquare), x and y are natural numbers.
-/

namespace OMA.S_mo_508621

theorem main : ∀ p : ℕ, p.Prime → p < 500 → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    ((∃ x y : ℕ, p = x ^ 2 + 65 * y ^ 2) ↔
      (IsSquare (5 : ZMod p) ∧ IsSquare (13 : ZMod p) ∧
        ∃ s : ZMod p, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s))) := by
  sorry

end OMA.S_mo_508621
