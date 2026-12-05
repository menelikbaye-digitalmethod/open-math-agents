import Mathlib

/-!
# Global functions on smooth varieties

Source: https://mathoverflow.net/questions/363621 (user158636, 2020-06-20; CC BY-SA).
Credit: @Toolbloxindex

Let $k$ be a field. Let $X\to \mathrm{Spec}\:k$ be a smooth morphism.
Is there a smooth separated morphism $X'\to \mathrm{Spec}\:k$ such that $\Gamma(X, \mathcal{O}_X)\approx \Gamma(X', \mathcal{O}_{X'})$ as $k$-algebras?

Conventions: The field and both schemes use a common arbitrary universe. The field is a
Mathlib `Field`, its spectrum is `Spec (CommRingCat.of k)`, and smoothness and
separatedness are Mathlib's morphism properties `Smooth` and `IsSeparated`. Both schemes
range over all `Scheme`s in that universe. Global sections are sections of the structure
sheaf on the top open `⊤`. Each structure morphism induces the algebra structure on
those sections by pullback, using the canonical identification of the global sections
of the field spectrum with the field. The symbol $\approx$ means existence of a
Mathlib `AlgEquiv` over $k$.

Not stated here: nothing.
-/

namespace OMA.S_mo_363621

open CategoryTheory AlgebraicGeometry

universe u

/-- The map from the field to global sections induced by the structure morphism. -/
noncomputable def globalSectionsRingHom {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) : k →+* Γ(X, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

theorem main :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
      (Smooth f →
        ∃ (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of k)),
          Smooth f' ∧ IsSeparated f' ∧
            (letI : Algebra k Γ(X, ⊤) := (globalSectionsRingHom f).toAlgebra
             letI : Algebra k Γ(X', ⊤) := (globalSectionsRingHom f').toAlgebra
             Nonempty (Γ(X, ⊤) ≃ₐ[k] Γ(X', ⊤)))) := by
  sorry

end OMA.S_mo_363621
