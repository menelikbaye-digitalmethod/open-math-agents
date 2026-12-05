import Mathlib

/-!
# MathOverflow 235933: Automorphism group of $\mathbf{C}$ over $\overline{\mathbf{Q}}$

Source: https://mathoverflow.net/questions/235933
Credit: @YevhenDiachenko0

Question 1 of the post (the only precise claim; Question 2 asks open-endedly for a description of
Aut(C / Qbar)): is it true that the field C of complex numbers is isomorphic to Qbar(T_i, i in I), a
purely transcendental extension of an algebraic closure Qbar of Q on some uncountable set I of variables?

`main` states this claim: there is an uncountable type `I` and a field isomorphism between `ℂ` and the
field of rational functions `FractionRing (MvPolynomial I (AlgebraicClosure ℚ))` in the variables
`T_i`, `i : I`, over Mathlib's algebraic closure of `ℚ`. Only a ring isomorphism is asked for (not
compatibility with a chosen embedding of Qbar), which is the weakest reading of isomorphic.
(The claim is false: C is algebraically closed, but T_i has no square root in Qbar(T).)
-/

namespace OMA.S_mo_235933

theorem main : ∃ (I : Type), Uncountable I ∧
    Nonempty (ℂ ≃+* FractionRing (MvPolynomial I (AlgebraicClosure ℚ))) := by
  sorry

end OMA.S_mo_235933
