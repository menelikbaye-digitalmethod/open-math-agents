import Mathlib

/-! # Checking the triangle axiom for Vec(C)
https://mathoverflow.net/questions/435518

Generator calculation in the linear Day convolution. `insert` represents the
balanced insertion of a summand into the convolution at c (equivalently one
may test against any vector space E). `expand` is the change of fusion-tree
coordinates defining the inverse associator. Coefficients can be absorbed in
the outer arrows. No orthogonality or choice of bases is needed.
-/
namespace OMA.S_mo_435518
open CategoryTheory MonoidalCategory Opposite
open scoped MonoidalCategory BigOperators
universe u
variable {C : Type u} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

structure Insertion (V W : Cᵒᵖ ⥤ ModuleCat.{u} ℂ) (c : C) (E : Type u)
    [AddCommGroup E] [Module ℂ E] where
  insert : ∀ {a b : C}, (c ⟶ a ⊗ b) →ₗ[ℂ] V.obj (op a) →ₗ[ℂ] W.obj (op b) →ₗ[ℂ] E
  slideL : ∀ {a a' b : C} (h : c ⟶ a ⊗ b) (m : a ⟶ a') (v : V.obj (op a')) (w : W.obj (op b)),
    insert h ((V.map m.op) v) w = insert (h ≫ m ▷ b) v w
  slideR : ∀ {a b b' : C} (h : c ⟶ a ⊗ b) (m : b ⟶ b') (v : V.obj (op a)) (w : W.obj (op b')),
    insert h v ((W.map m.op) w) = insert (h ≫ a ◁ m) v w

theorem main : ∀ {C : Type u} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    (V W : Cᵒᵖ ⥤ ModuleCat.{u} ℂ) 
    {c a b d t : C} {E : Type u} [AddCommGroup E] [Module ℂ E] (I : Insertion V W c E)
    (h : c ⟶ a ⊗ t) (k : t ⟶ b ⊗ d) (f : b ⟶ 𝟙_ C)
    (v : V.obj (op a)) (w : W.obj (op d))
    {n : ℕ} (s : Fin n → C) (p : ∀ i, c ⟶ s i ⊗ d) (q : ∀ i, s i ⟶ a ⊗ b)
    (expand : (∑ i, p i ≫ q i ▷ d) = h ≫ a ◁ k ≫ (α_ a b d).inv),
    (∑ i, I.insert (p i) ((V.map (q i ≫ a ◁ f ≫ (ρ_ a).hom).op) v) w) =
      I.insert h v ((W.map (k ≫ f ▷ d ≫ (λ_ d).hom).op) w) := by sorry
end OMA.S_mo_435518
