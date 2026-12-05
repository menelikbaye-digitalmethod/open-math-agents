import Mathlib.Logic.Basic

/-!
# Preservation of weak pullbacks by the free category monad on reflexive graphs

Source: https://mathoverflow.net/questions/161692/does-the-free-category-on-a-reflexive-graph-monad-preserve-weak-pullbacks-and-w

Consider the category of reflexive graphs and the monad `M` taking a reflexive graph `G` to the
underlying reflexive graph of the free category on `G`: its vertices are the vertices of `G`, and
its edges `x → x'` are the identity-free paths from `x` to `x'` in `G` (with the empty path serving
as the identity loop at each vertex). A morphism of reflexive graphs acts on identity-free paths by
applying the morphism edgewise and omitting any edges mapped to identity loops.

The question asks whether `M` preserves weak pullbacks (commutative squares satisfying the
universal property of a pullback without the uniqueness requirement).
-/

namespace OMA.S_mo_161692

/-- A reflexive graph: vertices, hom-sets of edges, and a distinguished identity loop at each vertex. -/
structure RGraph where
  V : Type
  E : V → V → Type
  idEdge : ∀ x : V, E x x

/-- A morphism of reflexive graphs preserves vertices, edges, and identity loops. -/
structure RGraphHom (G H : RGraph) where
  toV : G.V → H.V
  toE : ∀ {x y : G.V}, G.E x y → H.E (toV x) (toV y)
  map_id : ∀ x : G.V, toE (G.idEdge x) = H.idEdge (toV x)

/-- Composition of reflexive graph morphisms. -/
def RGraphHom.comp {G H K : RGraph} (g : RGraphHom H K) (f : RGraphHom G H) : RGraphHom G K where
  toV x := g.toV (f.toV x)
  toE e := g.toE (f.toE e)
  map_id x := by rw [f.map_id, g.map_id]

/-- An edge of a reflexive graph is an identity loop. -/
def IsIdEdge {G : RGraph} {x y : G.V} (e : G.E x y) : Prop :=
  ∃ h : x = y, e = h ▸ G.idEdge x

/-- Identity-free paths in a reflexive graph `G`: the morphisms of the free category on `G`. -/
inductive IdFreePath (G : RGraph) : G.V → G.V → Type
  | nil (x : G.V) : IdFreePath G x x
  | cons {x y z : G.V} (e : G.E x y) (he : ¬ IsIdEdge e) (p : IdFreePath G y z) :
      IdFreePath G x z

/-- The underlying reflexive graph of the free category on `G`. -/
def freeCat (G : RGraph) : RGraph where
  V := G.V
  E := IdFreePath G
  idEdge := IdFreePath.nil

open Classical in
/-- Action of a reflexive graph morphism on identity-free paths, dropping edges mapped to identities. -/
noncomputable def freeCatMapPath {G H : RGraph} (f : RGraphHom G H) :
    ∀ {x y : G.V}, IdFreePath G x y → IdFreePath H (f.toV x) (f.toV y)
  | _, _, IdFreePath.nil x => IdFreePath.nil (f.toV x)
  | _, _, IdFreePath.cons e _ p =>
      let q := freeCatMapPath f p
      if h : IsIdEdge (f.toE e) then
        (Classical.choose h).symm ▸ q
      else
        IdFreePath.cons (f.toE e) h q

/-- Action of the free-category monad `M` on reflexive graph morphisms. -/
noncomputable def freeCatMap {G H : RGraph} (f : RGraphHom G H) :
    RGraphHom (freeCat G) (freeCat H) where
  toV := f.toV
  toE := freeCatMapPath f
  map_id _ := rfl

/-- A commutative square in the category of reflexive graphs is a weak pullback if every cone over
the cospan factors (not necessarily uniquely) through the apex. -/
def IsWeakPullback {A B C D : RGraph}
    (p : RGraphHom A B) (q : RGraphHom A C)
    (f : RGraphHom B D) (g : RGraphHom C D) : Prop :=
  RGraphHom.comp f p = RGraphHom.comp g q ∧
  ∀ (X : RGraph) (u : RGraphHom X B) (v : RGraphHom X C),
    RGraphHom.comp f u = RGraphHom.comp g v →
    ∃ h : RGraphHom X A, RGraphHom.comp p h = u ∧ RGraphHom.comp q h = v

/-- The free category monad on reflexive graphs preserves weak pullbacks. -/
theorem main :
    ∀ (A B C D : RGraph) (p : RGraphHom A B) (q : RGraphHom A C)
      (f : RGraphHom B D) (g : RGraphHom C D),
      IsWeakPullback p q f g →
      IsWeakPullback (freeCatMap p) (freeCatMap q) (freeCatMap f) (freeCatMap g) := by
  sorry

end OMA.S_mo_161692
