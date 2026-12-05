import Mathlib

/-!
# Classification of one dimensional (non-commutative) formal group laws over $k[\epsilon]/(\epsilon^n)$

Source: https://mathoverflow.net/questions/339869
Credit: @yhay81

The question recalls that one-dimensional formal group laws over `ℚ`-algebras or reduced rings
are commutative, and states that over `k[ε]/(ε²)`, with `k` of characteristic `p > 0`, there
are non-commutative ones, for example `F(X, Y) = X + Y + ε X Y^p`. It then asks for the
classification of the non-commutative ones over `k[ε]/(εⁿ)`.

That example is stated here, for every field `k` of prime characteristic `p` (the question
takes `k` algebraically closed, which is not needed). The ring `k[ε]/(ε²)` is Mathlib's
`DualNumber k`. Since `F` is a polynomial, substituting power series into it is evaluating the
polynomial, so the formal group law axioms are polynomial identities in the variables
`X 0, X 1, X 2`: associativity `F(F(X, Y), Z) = F(X, F(Y, Z))` and `F(X, 0) = X = F(0, X)`.
Non-commutativity is `F(X, Y) ≠ F(Y, X)`.

Not stated here: the classification asked for.
-/

namespace OMA.S_mo_339869

open MvPolynomial in
theorem main :
    ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      let F : MvPolynomial (Fin 3) (DualNumber k) → MvPolynomial (Fin 3) (DualNumber k) →
          MvPolynomial (Fin 3) (DualNumber k) :=
        fun a b => a + b + C DualNumber.eps * a * b ^ p
      F (F (X 0) (X 1)) (X 2) = F (X 0) (F (X 1) (X 2)) ∧ F (X 0) 0 = X 0 ∧
        F 0 (X 0) = X 0 ∧ F (X 0) (X 1) ≠ F (X 1) (X 0) := by
  sorry

end OMA.S_mo_339869
