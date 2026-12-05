import Mathlib

/-!
# Monomorphisms of sheaves

Source: https://mathoverflow.net/questions/38499 (asked by Nikita, 2010-09-12)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question, quoted:

> Let $\phi : \mathcal{F} \rightarrow \mathcal{G}$ be a monomorphism in the category of sheaves
> of sets on some space $X$ (by this, I mean a monomorphism in the categorical sense : if
> $\psi_1,\psi_2 : \mathcal{H} \rightarrow \mathcal{F}$ are morphisms of sheaves on $X$ such that
> $\phi \circ \psi_1 = \phi \circ \psi_2$, then $\psi_1=\psi_2$). Question : must $\phi$ induce
> an injection on all stalks?

How each notion is read:
* "space `X`": an arbitrary topological space, as an object `X : TopCat.{u}`.
* "sheaves of sets on `X`": `TopCat.Sheaf (Type u) X`, i.e. `Type u`-valued presheaves on the
  opens of `X` that satisfy the sheaf condition. `Type u` is the universe of `X` itself, which is
  the standard reading of "sets". The statement holds for every universe `u`.
* "monomorphism in the categorical sense": `Mono φ` in the category `TopCat.Sheaf (Type u) X`.
  This means exactly that test morphisms `ψ₁ ψ₂ : H ⟶ F` from any *sheaf* `H` with
  `ψ₁ ≫ φ = ψ₂ ≫ φ` are equal, as in the question. It is not monicity in presheaves.
* "induce an injection on all stalks": for every point `x : X`, the map of stalks
  `(TopCat.Presheaf.stalkFunctor (Type u) x).map φ.1 : F.presheaf.stalk x → G.presheaf.stalk x`
  is `Function.Injective`. Here `φ.1` is the underlying morphism of presheaves.

The question asks whether this always holds. The expected answer is "yes", so `main` states the
positive answer for every space, every pair of sheaves and every monomorphism.
-/

universe u

namespace OMA.S_mo_38499

open CategoryTheory TopCat

theorem main :
    ∀ (X : TopCat.{u}) (F G : TopCat.Sheaf (Type u) X) (φ : F ⟶ G), Mono φ →
      ∀ x : X, Function.Injective ((TopCat.Presheaf.stalkFunctor (Type u) x).map φ.1) := by
  sorry

end OMA.S_mo_38499
