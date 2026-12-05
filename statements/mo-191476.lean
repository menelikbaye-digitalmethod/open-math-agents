import Mathlib

open CategoryTheory

namespace OMA.S_mo_191476

universe u v w

/-- Triviality of local system extension.
Source: https://mathoverflow.net/questions/191476

A short exact sequence of group-valued local systems with constant abelian
kernel splits precisely when each fiber has a splitting invariant under all
based loops. The indexing groupoid can be the fundamental groupoid of a space. -/
theorem main : ∀ (C : Type u) [Groupoid.{v} C] (A : Type w) [CommGroup A]
    (G H : C ⥤ GrpCat.{w})
    (i : (Functor.const C).obj (GrpCat.of A) ⟶ G) (p : G ⟶ H),
    (∀ x, Function.Injective (i.app x)) →
    (∀ x, Function.Surjective (p.app x)) →
    (∀ x (g : G.obj x), p.app x g = 1 ↔ ∃ a : A, i.app x a = g) →
    ((∃ s : H ⟶ G, s ≫ p = 𝟙 H) ↔
      ∀ x : C, ∃ σ : H.obj x ⟶ G.obj x,
        σ ≫ p.app x = 𝟙 (H.obj x) ∧
        ∀ ℓ : x ⟶ x, H.map ℓ ≫ σ = σ ≫ G.map ℓ) := by
  sorry

end OMA.S_mo_191476
