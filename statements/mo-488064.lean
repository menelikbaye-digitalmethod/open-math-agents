import Mathlib

/-!
# Skew group algebras by the group of order two in characteristic two

Source: https://mathoverflow.net/questions/488064
Credit: @harryxo

For a finite-dimensional semisimple algebra over a field of characteristic two, the
question asks whether its skew group algebra by a linear action of the group of order
two is a product of a dual number algebra over a semisimple algebra and a semisimple
algebra.

Formalization notes:
* A finite group of cardinality two is a model of the cyclic group of order two.
* The multiplicative semiring action consists of ring automorphisms because the
  acting monoid is a group. The scalar commutation class asserts linearity over the
  base field.
* The variable in the dual number factor commutes with the coefficients.
  The trivial square-zero extension of a ring by its regular bimodule implements
  this ring, including when the coefficient ring is noncommutative.
* Either factor may be zero, as when the skew group algebra is itself semisimple.
* A disproof would give such an action whose skew group algebra has no decomposition
  of the stated form.
-/

namespace OMA.S_mo_488064

theorem main : ∀ {k A G : Type} [Field k] [CharP k 2]
    [Ring A] [Algebra k A] [Module.Finite k A] [IsSemisimpleRing A]
    [Group G] [Fintype G] [MulSemiringAction G A] [SMulCommClass G k A],
    Fintype.card G = 2 →
      ∃ (A₁ A₂ : Type) (_ : Ring A₁) (_ : Ring A₂) (_ : Algebra k A₁) (_ : Algebra k A₂),
        IsSemisimpleRing A₁ ∧ IsSemisimpleRing A₂ ∧
          Nonempty (SkewMonoidAlgebra A G ≃ₐ[k] TrivSqZeroExt A₁ A₁ × A₂) := by
  sorry

end OMA.S_mo_488064
