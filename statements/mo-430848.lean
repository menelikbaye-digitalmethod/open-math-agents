import Mathlib

/-!
# Is Spec of a ring monoidal or anti-monoidal?

Source: https://mathoverflow.net/questions/430848

For commutative rings A and B, the question compares the two identifications of
Spec of the tensor product with the product of the two spectra in either order.

Formalization notes:
* The tensor product of commutative rings is over the integers. The products
  in the two formulas are categorical products of schemes.
* The equations between schemes are expressed by isomorphisms. The ordered
  comparison is specified by the projections induced by the two tensor
  inclusions. The reversed comparison is obtained by swapping product factors.
* The question also asks about the merits of the conventions. The projection
  equations and the swap formula capture their mathematical relationship.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace OMA.S_mo_430848

theorem main : ∀ (A B : CommRingCat.{u}),
    ∃ (e : Spec (.of (A ⊗[ℤ] B)) ≅ (Spec A ⨯ Spec B))
      (eSwap : Spec (.of (A ⊗[ℤ] B)) ≅ (Spec B ⨯ Spec A)),
      e.hom ≫ prod.fst = Spec.map (CommRingCat.coproductCocone A B).inl ∧
      e.hom ≫ prod.snd = Spec.map (CommRingCat.coproductCocone A B).inr ∧
      eSwap = e ≪≫ prod.braiding (Spec A) (Spec B) := by
  sorry

end OMA.S_mo_430848
