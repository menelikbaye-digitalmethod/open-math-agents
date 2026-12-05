import Mathlib

/-!
# Solving efficiently a quadratic equation in a large finite field of characteristic two

Source: https://mathoverflow.net/questions/435993

For the specified polynomial representation, solve a binary linear system.
Column j is the coefficient vector of the remainder of a X^(2j) + b X^j
modulo the defining polynomial. Gaussian elimination over the two-element
field gives all solutions of a x² + b x = c, including degenerate cases.
-/

namespace OMA.S_mo_435993

open Polynomial

noncomputable def modulus : (ZMod 2)[X] := X ^ 128 + X ^ 7 + X ^ 2 + X + 1

theorem main : ∀ (p : (ZMod 2)[X]) (_hp : p = modulus) (h : p.Monic) (a b c : AdjoinRoot p),
    let B := (AdjoinRoot.powerBasis' h).basis
    let M : Matrix (Fin p.natDegree) (Fin p.natDegree) (ZMod 2) :=
      fun i j => (AdjoinRoot.modByMonicHom h
        (a * AdjoinRoot.root p ^ (2 * (j : ℕ)) +
          b * AdjoinRoot.root p ^ (j : ℕ))).coeff i
    ∀ x : AdjoinRoot p,
      a * x ^ 2 + b * x = c ↔ M.mulVec (B.repr x) = B.repr c := by
  sorry

end OMA.S_mo_435993
