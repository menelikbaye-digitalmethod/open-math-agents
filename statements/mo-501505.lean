import Mathlib

/-! # 3-Morphisms for one object categories
Source: https://mathoverflow.net/questions/501505

Ordinary categories are regarded as locally discrete bicategories. For the
functors BG → BH induced by two group homomorphisms, transformations have
conjugating elements as their components. A modification exists exactly when
these elements are equal, and it is unique if it exists. Thus there are no
additional nonidentity 3-cells relating distinct conjugations.
-/
namespace OMA.S_mo_501505
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

abbrev groupFunctor {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    LocallyDiscrete (SingleObj G) ⥤ᵖ LocallyDiscrete (SingleObj H) :=
  ((SingleObj.mapHom G H) φ).toPseudofunctor

abbrev base (G : Type*) : LocallyDiscrete (SingleObj G) := ⟨SingleObj.star G⟩

theorem main : ∀ {G H : Type*} [Group G] [Group H] (φ ψ : G →* H)
    (η θ : Pseudofunctor.StrongTrans (groupFunctor φ) (groupFunctor ψ)),
    (∀ x : G, (η.app (base G)).as * φ x = ψ x * (η.app (base G)).as) ∧
    (∀ x : G, (θ.app (base G)).as * φ x = ψ x * (θ.app (base G)).as) ∧
    Subsingleton (Pseudofunctor.StrongTrans.Modification η θ) ∧
    (Nonempty (Pseudofunctor.StrongTrans.Modification η θ) ↔
      (η.app (base G)).as = (θ.app (base G)).as) := by sorry
end OMA.S_mo_501505
