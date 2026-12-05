import Mathlib
/-! # What is the right categorical framework for diagonal approximations, cup and cap products and identities between them?
https://mathoverflow.net/questions/186941

Use external coefficients: the cup of cochains valued in A and B takes values in A ⊗ B (postcompose with a coefficient pairing for an internal product). Capping evaluates the cochain on the first output of the diagonal and retains the other chain. These arrow identities apply directly in a monoidal homotopy category; no choice of chain-level homotopies enters them.
-/
namespace OMA.S_mo_186941
open CategoryTheory MonoidalCategory
variable {K : Type*} [Category K] [MonoidalCategory K] {C A B : K} [ComonObj C]
def cup (f : C ⟶ A) (g : C ⟶ B) : C ⟶ A ⊗ B := ComonObj.comul ≫ (f ⊗ₘ g)
def cap (f : C ⟶ A) : C ⟶ A ⊗ C := cup f (𝟙 C)

theorem main : ∀ {K : Type*} [Category K] [MonoidalCategory K] [SymmetricCategory K]
    {C A B D : K} [ComonObj C] [IsCommComonObj C]
    (f : C ⟶ A) (g : C ⟶ B) (h : C ⟶ D),
    cup (cup f g) h ≫ (α_ A B D).hom = cup f (cup g h) ∧
    cup f g ≫ (β_ A B).hom = cup g f ∧
    cap (cup f g) ≫ (α_ A B C).hom = cap f ≫ A ◁ cap g ∧
    cap f ≫ A ◁ g = cup f g ∧
    cap (ComonObj.counit (X := C)) ≫ (λ_ C).hom = 𝟙 C := by sorry
end OMA.S_mo_186941
