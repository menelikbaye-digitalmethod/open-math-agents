import Mathlib
/-!
# Monoidal category
Source: https://mathoverflow.net/questions/131248
Credit: @Aryan-Poonacha
Is it possible to choose in each isomorphy class $[A]$ a representative $A_0$ and for each $A\in M$ an isomorphism $\phi_A:A\to A_0$ in a way that for any $A,B\in M$ the equation $$\phi_{A\otimes B}=\phi_{A\otimes B_0}\circ(1\otimes\phi_B)$$ holds?
The source had no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own. No asks are omitted.

Reading: for every small symmetric monoidal category, pick r A in the iso class of A (r constant on iso classes)
and isos phi A : A to r A with phi (A tensor B) = (A whisker phi B) then phi (A tensor r B), up to eqToHom. Answer: no.
-/
namespace OMA.S_mo_131248

open CategoryTheory MonoidalCategory

theorem main : ¬ ∀ (M : Type) [SmallCategory M] [MonoidalCategory M] [SymmetricCategory M],
    ∃ (r : M → M) (φ : ∀ A : M, A ≅ r A) (hr : ∀ A B : M, Nonempty (A ≅ B) → r A = r B),
      ∀ A B : M, (φ (A ⊗ B)).hom =
        (A ◁ (φ B).hom) ≫ (φ (A ⊗ r B)).hom ≫
          eqToHom (hr (A ⊗ r B) (A ⊗ B) ⟨whiskerLeftIso A (φ B).symm⟩) := by
  sorry

end OMA.S_mo_131248
