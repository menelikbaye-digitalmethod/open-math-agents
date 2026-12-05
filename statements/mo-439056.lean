import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Block-cut trees for strongly connected digraphs

https://mathoverflow.net/questions/439056

A block is a maximal nonempty vertex set in which every ordered pair of
distinct vertices has two distinct internally vertex-disjoint directed
paths contained in the set. The ordinary block-cut construction takes
incidences between the blocks and the vertices shared between blocks.
-/

namespace OMA.S_mo_439056

variable {V : Type}

def IsPathIn (G : Digraph V) (B : Set V) (s t : V) (internal : List V) : Prop :=
  let vertices := s :: (internal ++ [t])
  vertices.Nodup ∧ vertices.IsChain G.Adj ∧ ∀ v ∈ vertices, v ∈ B

def TwoStrong (G : Digraph V) (B : Set V) : Prop :=
  ∀ s ∈ B, ∀ t ∈ B, s ≠ t →
    ∃ p q, p ≠ q ∧ List.Disjoint p q ∧ IsPathIn G B s t p ∧ IsPathIn G B s t q

def IsBlock (G : Digraph V) (B : Set V) : Prop :=
  B.Nonempty ∧ TwoStrong G B ∧
    ∀ C, B ⊆ C → TwoStrong G C → C ⊆ B

def IsShared (G : Digraph V) (v : V) : Prop :=
  ∃ B C, IsBlock G B ∧ IsBlock G C ∧ B ≠ C ∧ v ∈ B ∧ v ∈ C

def blockCutGraph (G : Digraph V) :
    SimpleGraph ({B // IsBlock G B} ⊕ {v // IsShared G v}) where
  Adj x y := match x, y with
    | .inl B, .inr v => v.val ∈ B.val
    | .inr v, .inl B => v.val ∈ B.val
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact (fun h => h)⟩
  loopless := ⟨by intro x; cases x <;> exact (fun h => h)⟩

theorem main : ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V),
    Std.Irrefl G.Adj → (∀ s t, Relation.ReflTransGen G.Adj s t) →
    (blockCutGraph G).IsTree := by
  sorry

end OMA.S_mo_439056
