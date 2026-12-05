import Mathlib

/-!
# Tree decompositions as order-reversing maps from the face poset
A graph face is a singleton vertex or an edge. Assign each face a nonempty connected
subtree of the decomposition tree, reversing face inclusion. On vertices the subtree
is the set of bags containing that vertex. This is equivalent to the usual bag axioms.

Source: https://mathoverflow.net/questions/120520
Credit: @RGerhardt-Pressmind
-/

namespace OMA.S_mo_120520

inductive Face (V : Type) (G : SimpleGraph V) where
  | vert (v : V)
  | edge (u v : V) (h : G.Adj u v)

def support {V : Type} {G : SimpleGraph V} : Face V G → Set V
  | .vert v => {v}
  | .edge u v _ => {u,v}

def subtree {T : Type} (tree : SimpleGraph T) (s : Set T) :=
  s.Nonempty ∧ (tree.induce s).Preconnected

def bagAxioms {V T : Type} (G : SimpleGraph V) (tree : SimpleGraph T) (Y : V → Set T) :=
  (∀ v, subtree tree (Y v)) ∧ ∀ u v, G.Adj u v → (Y u ∩ Y v).Nonempty

theorem main : ∀ {V T : Type} (G : SimpleGraph V) (tree : SimpleGraph T) (Y : V → Set T),
  bagAxioms G tree Y ↔ ∃ F : Face V G → Set T,
    (∀ v, F (.vert v) = Y v) ∧ (∀ a, subtree tree (F a)) ∧
    (∀ (v : V) (a : Face V G), v ∈ support a → F a ⊆ F (.vert v)) ∧
    (∀ u v h, F (.edge u v h) = F (.edge v u h.symm)) := by
  sorry

end OMA.S_mo_120520
