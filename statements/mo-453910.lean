import Mathlib
/-! # Compatibility of different exchange structures
https://mathoverflow.net/questions/453910
-/
namespace OMA.S_mo_453910
open CategoryTheory
universe v u
variable {U T X Y : Type u} [Category.{v} U] [Category.{v} T] [Category.{v} X] [Category.{v} Y]
variable {p : U ⥤ T} {P : T ⥤ U} {q : X ⥤ Y} {Q : Y ⥤ X} {f : U ⥤ X} {F : X ⥤ U} {g : T ⥤ Y} {G : Y ⥤ T}
variable (ap : P ⊣ p) (aq : Q ⊣ q) (af : f ⊣ F) (ag : g ⊣ G) (e : p ⋙ g ≅ f ⋙ q)
def exL (t : T) : Q.obj (g.obj t) ⟶ f.obj (P.obj t) :=
  (aq.homEquiv (g.obj t) (f.obj (P.obj t))).symm (g.map (ap.unit.app t) ≫ e.hom.app (P.obj t))
def exR (x : X) : p.obj (F.obj x) ⟶ G.obj (q.obj x) :=
  (ag.homEquiv (p.obj (F.obj x)) (q.obj x)) (e.hom.app (F.obj x) ≫ q.map (af.counit.app x))
/-- Taking mates of the inverses of the two base-change exchanges gives the same mixed exchange. -/
theorem main : ∀ (hl : ∀ t, IsIso (exL ap aq e t)) (hr : ∀ x, IsIso (exR af ag e x)) (y : Y),
 (af.homEquiv (P.obj (G.obj y)) (Q.obj y)) (inv (exL ap aq e (G.obj y)) ≫ Q.map (ag.counit.app y)) =
 (ap.homEquiv (G.obj y) (F.obj (Q.obj y))).symm (G.map (aq.unit.app y) ≫ inv (exR af ag e (Q.obj y))) := by sorry
end OMA.S_mo_453910
