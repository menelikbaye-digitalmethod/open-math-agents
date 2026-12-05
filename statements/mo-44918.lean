import Mathlib

/-!
# Transitivity of the norm in a tower of finite free algebras

Let `C → B → A` be a tower of commutative rings such that `A` is a finite free `B`-algebra and `B`
is a finite free `C`-algebra. The question asks for a coordinate-free proof of
`N_{A/C} = N_{B/C} ∘ N_{A/B}`, where `N_{A/C}(a)` is the determinant of multiplication by `a`.

This file formalizes that identity for all elements `a : A`, with `Algebra.norm` (the determinant of
the multiplication map, as in the question) in Mathlib's setting of finite free towers
(`IsScalarTower C B A`). It does not formalize the request that the proof be coordinate-free;
only the statement of the identity is formalized.

Source: https://mathoverflow.net/questions/44918
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_44918

theorem main : ∀ (C B A : Type) [CommRing C] [CommRing B] [CommRing A]
    [Algebra C B] [Algebra B A] [Algebra C A] [IsScalarTower C B A]
    [Module.Free C B] [Module.Finite C B] [Module.Free B A] [Module.Finite B A] (a : A),
    Algebra.norm C a = Algebra.norm C (Algebra.norm B a) := by
  sorry

end OMA.S_mo_44918
