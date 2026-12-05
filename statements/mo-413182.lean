import Mathlib
/-! # Symmetric product in arbitrary categories
Source: https://mathoverflow.net/questions/413182

Canonical coordinate permutations give symmetric powers whenever products,
coproducts and coequalizers exist. The quotient has the invariant-map universal
property. No independently chosen swap isomorphisms are used.
-/
namespace OMA.S_mo_413182
open CategoryTheory CategoryTheory.Limits
universe u v
noncomputable def perm {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (∏ᶜ fun _ : Fin n => X) ⟶ (∏ᶜ fun _ : Fin n => X) :=
  Pi.lift (fun i => Pi.π (fun _ : Fin n => X) (σ i))

theorem main : ∀ (C : Type u) [Category.{v} C] [HasFiniteProducts C]
    [HasColimits C] (X : C) (n : ℕ),
    perm X n 1 = 𝟙 _ ∧
    (∀ σ τ, perm X n (σ * τ) = perm X n σ ≫ perm X n τ) ∧
    ∃ (Q : C) (q : (∏ᶜ fun _ : Fin n => X) ⟶ Q),
      (∀ σ, perm X n σ ≫ q = q) ∧
      ∀ (Y : C) (f : (∏ᶜ fun _ : Fin n => X) ⟶ Y),
        (∀ σ, perm X n σ ≫ f = f) → ∃! g : Q ⟶ Y, q ≫ g = f := by sorry
end OMA.S_mo_413182
