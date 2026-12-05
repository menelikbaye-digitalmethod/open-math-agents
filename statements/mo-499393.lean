import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_499393

/--
Title: Rational sections of algebraic groups
Source: https://mathoverflow.net/questions/499393

For the quotient morphism `f : G ⟶ Q = G/H`, the type-correct equation is
`f ∘ s = id_Q`. If `Q` is integral, its generic fiber must have a
`k(Q)`-point, and this condition suffices. In fact the statement holds for
any locally finite type morphism with integral target, not only group
quotient homomorphisms. A point of the generic fiber means a section of
its projection to `Spec k(Q)`.
-/
theorem main :
    ∀ {G Q : Scheme} [IsIntegral Q] (f : G ⟶ Q) [LocallyOfFiniteType f],
      (∃ s : Q ⤏ G, s.compHom f = (𝟙 Q : Q ⟶ Q).toRationalMap) ↔
        let η := Q.fromSpecStalk (genericPoint Q)
        ∃ p : Spec Q.functionField ⟶ pullback f η, p ≫ pullback.snd f η = 𝟙 _ := by sorry

end OMA.S_mo_499393
