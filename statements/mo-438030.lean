import Mathlib
/-! # Simple type theory: equational axioms validated by biCartesian closed categories
https://mathoverflow.net/questions/438030

Use the finite-set normal-form presentation of the free bicartesian closed category
on no generators. An object in this presentation is a finite sum of units, and a
term maps each summand of the context to a summand of the result. -/
namespace OMA.S_mo_438030
open CategoryTheory CategoryTheory.Limits
universe u v
noncomputable def interp {C : Type u} [Category.{v} C] [HasTerminal C]
    [HasFiniteCoproducts C] {n m : ℕ} (f : Fin n → Fin m) :
    (∐ fun _ : Fin n => ⊤_ C) ⟶ (∐ fun _ : Fin m => ⊤_ C) :=
  Sigma.desc (fun i => Sigma.ι (fun _ : Fin m => ⊤_ C) (f i))

theorem main : ∃ (C : Type u) (_ : Category.{v} C) (_ : CartesianMonoidalCategory C)
    (_ : MonoidalClosed C) (_ : HasTerminal C) (_ : HasFiniteCoproducts C),
    (∃ (X Y : C) (p q : X ⟶ Y), p ≠ q) ∧
    ∃ (n m : ℕ) (f g : Fin n → Fin m), f ≠ g ∧ interp (C := C) f = interp g := by sorry
end OMA.S_mo_438030
