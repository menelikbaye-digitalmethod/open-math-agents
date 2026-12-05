import Mathlib

/-!
# A factorization game

Source: https://mathoverflow.net/questions/330862
Credit: @zarnab222-dev

As an illustration the source asserts: if I can change only monomials of degree smaller than
(p-10)/4, then you win by choosing B(x) := x^(p-1) - n x^(p-3), where n is a quadratic
non-residue modulo p; to see this, suppose that R is a polynomial of degree d such that
Q(x) := x^(p-1) - n x^(p-3) + R(x) splits into linear factors, and show that d >= (p-10)/4.
This states that claim for every prime p, every non-square n in ZMod p and every polynomial R
over ZMod p: if X^(p-1) - n X^(p-3) + R splits into linear factors over ZMod p (Mathlib's
Polynomial.Splits), then p <= 4 d + 10 with d = R.natDegree (so d >= (p-10)/4). For R = 0 we use
d = 0, which makes the statement slightly stronger than the source's.
-/

namespace OMA.S_mo_330862

open Polynomial

theorem main : ∀ p : ℕ, p.Prime → ∀ n : ZMod p, ¬ IsSquare n → ∀ R : (ZMod p)[X],
    (X ^ (p - 1) - C n * X ^ (p - 3) + R).Splits → p ≤ 4 * R.natDegree + 10 := by
  sorry

end OMA.S_mo_330862
