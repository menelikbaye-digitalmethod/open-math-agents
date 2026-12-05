import Mathlib

/-! # Categorical setting for representations of topological groups in classical sense
https://mathoverflow.net/questions/303127

Use the functor of points on topological spaces. A representation on the
module of V-valued points is an action on sections, linear over scalar-valued
sections and natural for pullback along every continuous map.
-/
namespace OMA.S_mo_303127
universe u
variable (K G V : Type u) [NontriviallyNormedField K] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup V] [NormedSpace K V] [CompleteSpace V]

structure ClassicalRep where
  act : C(G × V, V)
  unit_act : ∀ v, act (1,v) = v
  mul_act : ∀ g h v, act (g*h,v) = act (g,act (h,v))
  add_act : ∀ g v w, act (g,v+w) = act (g,v) + act (g,w)
  scalar_act : ∀ g (c : K) v, act (g,c • v) = c • act (g,v)

def scale {X : Type u} [TopologicalSpace X] (c : C(X,K)) (v : C(X,V)) : C(X,V) :=
  ⟨fun x => c x • v x, c.continuous.smul v.continuous⟩

structure PointsRep where
  act : ∀ (X : Type u) [TopologicalSpace X], C(X,G) → C(X,V) → C(X,V)
  naturality : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Y,X)) (g : C(X,G)) (v : C(X,V)),
    (act X g v).comp f = act Y (g.comp f) (v.comp f)
  unit_act : ∀ (X : Type u) [TopologicalSpace X] (v : C(X,V)), act X 1 v = v
  mul_act : ∀ (X : Type u) [TopologicalSpace X] (g h : C(X,G)) (v : C(X,V)),
    act X (g*h) v = act X g (act X h v)
  add_act : ∀ (X : Type u) [TopologicalSpace X] (g : C(X,G)) (v w : C(X,V)),
    act X g (v+w) = act X g v + act X g w
  scalar_act : ∀ (X : Type u) [TopologicalSpace X] (g : C(X,G)) (c : C(X,K)) (v : C(X,V)),
    act X g (scale K V c v) = scale K V c (act X g v)

theorem main : ∃ e : ClassicalRep K G V ≃ PointsRep K G V,
    ∀ r (X : Type u) [TopologicalSpace X] (g : C(X,G)) (v : C(X,V)) (x : X),
      (e r).act X g v x = r.act (g x,v x) := by sorry
end OMA.S_mo_303127
