import Mathlib

/-!
# When a quotient of a polynomial ring is a polynomial ring

Source: https://mathoverflow.net/questions/121177
Answer and criterion: https://mathoverflow.net/a/176408
Credit: @harryxo

The source asks for a criterion for a quotient of a polynomial ring over a
field to be a polynomial ring. The answer gives the following criterion
for the quotient: the defining ideal is prime, and the quotient admits
a set of algebra generators of size equal to its transcendence degree.

Formalization notes:
* The isomorphism is an isomorphism of algebras over the coefficient field.
* Finite sets of variables and finite families of generators are indexed by
  Fin n and Fin m, respectively. The family generates when its algebra adjoin
  is the whole quotient.
* The transcendence degree is the cardinal-valued Mathlib definition, compared
  to the natural number m as a cardinal. In the prime case this is the
  transcendence degree of the fraction field over the coefficient field.
-/

namespace OMA.S_mo_121177

theorem main :
    ∀ (k : Type) [Field k] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)),
      let A := MvPolynomial (Fin n) k ⧸ I
      (∃ m : ℕ, Nonempty (MvPolynomial (Fin m) k ≃ₐ[k] A)) ↔
        I.IsPrime ∧ ∃ (m : ℕ) (a : Fin m → A),
          Algebra.adjoin k (Set.range a) = ⊤ ∧ Algebra.trdeg k A = (m : Cardinal) := by
  sorry

end OMA.S_mo_121177
