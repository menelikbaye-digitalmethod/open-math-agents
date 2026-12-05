import Mathlib
/-! # Defining structure maps of spectra by lifting from the homotopy category
Source: https://mathoverflow.net/questions/285593

A cylinder comparison theorem for sequential prespectra. The cylinder functor
`I` is tensor with the interval, `e` its endpoint inclusions, and `diag` repeats
the interval coordinate. `swap` moves suspension past the interval tensor.
`W` denotes level weak equivalence. The endpoint inclusions are assumed weak
equivalences. Given homotopies of structure maps, the conclusion supplies a
common prespectrum and strict, levelwise weak equivalences from both choices.
-/
namespace OMA.S_mo_285593
open CategoryTheory
universe v u
variable {C : Type u} [Category.{v} C]
structure Pre (S : C ⥤ C) where
  X : ℕ → C
  step : ∀ n, S.obj (X n) ⟶ X (n+1)
structure Strict {S : C ⥤ C} (A B : Pre S) where
  app : ∀ n, A.X n ⟶ B.X n
  comm : ∀ n, S.map (app n) ≫ B.step n = A.step n ≫ app (n+1)

theorem main : ∀ (S I : C ⥤ C) (W : ∀ {A B : C}, (A ⟶ B) → Prop)
    (e : Bool → (𝟭 C ⟶ I)),
    (∀ b X, W ((e b).app X)) →
    ∀ (diag : ∀ X, I.obj X ⟶ I.obj (I.obj X)),
    (∀ b X, (e b).app X ≫ diag X = (e b).app X ≫ (e b).app (I.obj X)) →
    ∀ (swap : ∀ X, S.obj (I.obj X) ⟶ I.obj (S.obj X)),
    (∀ b X, S.map ((e b).app X) ≫ swap X = (e b).app (S.obj X)) →
    ∀ (X : ℕ → C) (f : Bool → ∀ n, S.obj (X n) ⟶ X (n+1))
    (H : ∀ n, I.obj (S.obj (X n)) ⟶ X (n+1)),
    (∀ b n, (e b).app _ ≫ H n = f b n) →
    ∃ Z : Pre S, ∀ b, ∃ p : Strict (Pre.mk X (f b)) Z, ∀ n, W (p.app n) := by sorry
end OMA.S_mo_285593
