import Mathlib

namespace OMA.S_mo_195212

abbrev ResidueField := AlgebraicClosure (ZMod 2)

/-- A counterexample to descent as asked in MathOverflow 195212, using the
geometric point of Spec F₂. Its strict local ring is the algebraic closure
of F₂, since F₂ is perfect. Both base-changed algebras are polynomial
algebras in variables indexed by that closure. -/
theorem main :
    ∃ f : MvPolynomial ResidueField ResidueField →ₐ[ResidueField]
        MvPolynomial ResidueField ResidueField,
      Function.Injective f ∧
      ∀ (A : Type) [CommRing A] [Algebra (ZMod 2) A] [Algebra.Etale (ZMod 2) A]
        (g : A →ₐ[ZMod 2] ResidueField),
        ¬ ∃ h : MvPolynomial ResidueField A →ₐ[A] MvPolynomial ResidueField A,
          ∀ p, MvPolynomial.map g.toRingHom (h p) = f (MvPolynomial.map g.toRingHom p) := by
  sorry

end OMA.S_mo_195212
