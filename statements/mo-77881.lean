import Mathlib
/-! # Can we obtain cotriples from certain simplicial objects?
https://mathoverflow.net/questions/77881
-/
namespace OMA.S_mo_77881
open CategoryTheory
universe v u
variable {C : Type u} [Category.{v} C]
def powers (G : C ⥤ C) : ℕ → C ⥤ C
| 0 => G
| n+1 => powers G n ⋙ G
def face (G : C ⥤ C) (e : G ⟶ 𝟭 C) (X : C) : (n : ℕ) → Fin (n+2) → ((powers G (n+1)).obj X ⟶ (powers G n).obj X)
| 0, i => Fin.cases (e.app (G.obj X)) (fun _ => G.map (e.app X)) i
| n+1, i => Fin.cases (e.app ((powers G (n+1)).obj X)) (fun j => G.map (face G e X n j)) i
def degen (G : C ⥤ C) (d : G ⟶ G ⋙ G) (X : C) : (n : ℕ) → Fin (n+1) → ((powers G n).obj X ⟶ (powers G (n+1)).obj X)
| 0, _ => d.app X
| n+1, i => Fin.cases (d.app ((powers G n).obj X)) (fun j => G.map (degen G d X n j)) i
 def level (F : C ⥤ SimplicialObject C) (n : ℕ) : C ⥤ C := F ⋙ (evaluation _ _).obj (Opposite.op (SimplexCategory.mk n))
structure Coordinates (F : C ⥤ SimplicialObject C) (G : C ⥤ C) (e : G ⟶ 𝟭 C) (d : G ⟶ G ⋙ G) where
  iso : (n : ℕ) → level F n ≅ powers G n
  face_eq (X : C) (n : ℕ) (i : Fin (n+2)) : (F.obj X).δ i ≫ (iso n).hom.app X = (iso (n+1)).hom.app X ≫ face G e X n i
  degen_eq (X : C) (n : ℕ) (i : Fin (n+1)) : (F.obj X).σ i ≫ (iso (n+1)).hom.app X = (iso n).hom.app X ≫ degen G d X n i
theorem main : ∀ (F : C ⥤ SimplicialObject C),
    (∃ T : Comonad C, Nonempty (Coordinates F T.toFunctor T.ε T.δ)) ↔
    ∃ (G : C ⥤ C) (e : G ⟶ 𝟭 C) (d : G ⟶ G ⋙ G), Nonempty (Coordinates F G e d) := by sorry
end OMA.S_mo_77881
