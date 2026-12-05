import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Can non-planar degree-8 graphs support Game of Life glider dynamics?
Source: mla1290, https://mathoverflow.net/questions/504642 (CC BY-SA 4.0).

Neighbors are represented by finite sets. The multiset signature lists the
status and the number of live neighbors at every live cell or neighbor of a
live cell. All remaining cells are dead and see zero live neighbors.
For the square-tessellation obstruction we require an edge in neither a
triangle nor a simple quadrilateral. Each edge of a regular square cellulation
lies on a square. If face diagonals also count as neighbors (Moore adjacency),
each adjacency belongs to a triangle. Displacement is by a graph automorphism.
Every vertex observes some copy of a glider: it lies in the image of the
closed neighborhood of a seed under a graph symmetry. This expresses the
spatial repetition discussed
in the author's comment https://mathoverflow.net/questions/504642#comment1315632_504642.
-/

namespace OMA.S_mo_504642

abbrev Plane := ℤ × ℤ

def directions : Fin 8 → Plane :=
  ![(-1,-1), (-1,0), (-1,1), (0,-1), (0,1), (1,-1), (1,0), (1,1)]

def squareNeighbors (p : Plane) : Finset Plane :=
  Finset.univ.image fun i => p + directions i

def glider : Finset Plane := {(1,0), (2,1), (0,2), (1,2), (2,2)}

variable {V : Type} [DecidableEq V]

def vicinity (N : V → Finset V) (A : Finset V) := A ∪ A.biUnion N

def life (N : V → Finset V) (A : Finset V) : Finset V :=
  (vicinity N A).filter fun v =>
    (A ∩ N v).card = 3 ∨ (v ∈ A ∧ (A ∩ N v).card = 2)

def signature (N : V → Finset V) (A : Finset V) : Multiset (Bool × ℕ) :=
  (vicinity N A).val.map fun v => (decide (v ∈ A), (A ∩ N v).card)

def preserves (N : V → Finset V) (T : V ≃ V) :=
  ∀ v, (N v).map T.toEmbedding = N (T v)

def obstructingEdge (N : V → Finset V) (u v : V) : Prop :=
  v ∈ N u ∧ (∀ x ∈ N u, x ≠ v → x ∉ N v ∧ ∀ y ∈ N v, y ≠ u → y ∉ N x)

def supportsGlider (N : V → Finset V) (T : V ≃ V) (A : Finset V) :=
  A.card = 5 ∧ (life N)^[4] A = A.map T.toEmbedding ∧
    (∀ p : Fin 4, signature N ((life N)^[p.val] A) =
      signature squareNeighbors ((life squareNeighbors)^[p.val] glider)) ∧
    (∀ k : ℕ, 0 < k → A.map (T ^ k).toEmbedding ≠ A)

theorem main : ∃ (V : Type) (_ : DecidableEq V) (N : V → Finset V)
    (T : V ≃ V) (A : Finset V),
    (∀ v, (N v).card = 8 ∧ v ∉ N v) ∧
    (∀ u v, v ∈ N u → u ∈ N v) ∧
    (∀ u v, Relation.EqvGen (fun x y => y ∈ N x) u v) ∧
    (∃ u v, obstructingEdge N u v) ∧ preserves N T ∧ supportsGlider N T A ∧
    (∀ v, ∃ (B : Finset V) (S : V ≃ V), supportsGlider N T B ∧ preserves N S ∧
      v ∈ (vicinity N B).map S.toEmbedding) := by
  sorry

end OMA.S_mo_504642
