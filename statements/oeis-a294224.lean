import Mathlib

/-!
# The largest skewness of an n-vertex graph (OEIS A294224)

Source: https://oeis.org/A294224, Eric W. Weisstein, OEIS Foundation, CC BY-SA 4.0.

Skewness is the minimum number of edges whose removal makes a graph planar.
For n ≥ 4, a simple graph is planar exactly when it is a spanning subgraph
of the one-skeleton of a triangulated 2-sphere on the same vertices.
We encode the sphere by the ordinary two-dimensional Pachner moves on the
tetrahedral sphere: splitting a face, flipping a diagonal, and their inverses.
Pachner's theorem identifies this combinatorial description with triangulations
of the PL 2-sphere. See Burton, Datta, Singh and Spreer,
https://arxiv.org/abs/1403.5862, for the characterization by these moves. Graphs may have isolated vertices.

The length of the row starting at skewness zero is one plus the greatest
attained skewness. The central polygonal number A000124(t) is 1 + t(t+1)/2.
-/

namespace OMA.S_oeis_a294224

abbrev Face := Finset ℕ
structure Mesh where
  vertices : Finset ℕ
  edges : Finset Face
  faces : Finset Face

def tetrahedron (v : Finset ℕ) : Mesh := ⟨v, v.powersetCard 2, v.powersetCard 3⟩

def spokes (f : Face) (z : ℕ) : Finset Face := f.image (fun x => {z,x})
def cone (f : Face) (z : ℕ) : Finset Face := (f.powersetCard 2).image (insert z)
def splitFace (K : Mesh) (f : Face) (z : ℕ) : Mesh :=
  ⟨insert z K.vertices, K.edges ∪ spokes f z, K.faces.erase f ∪ cone f z⟩

def sides (diag opp : Face) : Finset Face := opp.image (fun z => insert z diag)
def flipEdge (K : Mesh) (diag opp : Face) : Mesh :=
  ⟨K.vertices, insert opp (K.edges.erase diag), (K.faces \ sides diag opp) ∪ sides opp diag⟩

inductive Move : Mesh → Mesh → Prop
  | split (K : Mesh) (f : Face) (z : ℕ) (hf : f ∈ K.faces) (h3 : f.card = 3)
      (hv : f ⊆ K.vertices) (hz : z ∉ K.vertices)
      (fresh : Disjoint K.edges (spokes f z)) : Move K (splitFace K f z)
  | flip (K : Mesh) (d e : Face) (hd : d ∈ K.edges) (he : e ∉ K.edges)
      (hs : d.card = 2) (ht : e.card = 2) (disj : Disjoint d e)
      (adjacent : K.faces.filter (fun f => d ⊆ f) = sides d e) : Move K (flipEdge K d e)

def consistent (K : Mesh) : Prop :=
  (∀ f ∈ K.faces, f.card=3) ∧
  (∀ e, e ∈ K.edges ↔ e.card=2 ∧ ∃ f ∈ K.faces, e ⊆ f) ∧
  (∀ z, z ∈ K.vertices ↔ ∃ f ∈ K.faces, z ∈ f)

inductive Sphere : Mesh → Prop
  | tetra (v : Finset ℕ) (hv : v.card = 4) : Sphere (tetrahedron v)
  | forward {K L : Mesh} (h : Sphere K) (step : Move K L) : Sphere L
  | backward {K L : Mesh} (h : Sphere L) (step : Move K L) (valid : consistent K) : Sphere K

def planar (v : Finset ℕ) (e : Finset Face) : Prop :=
  ∃ K, Sphere K ∧ K.vertices=v ∧ e ⊆ K.edges

def deletionCounts (v : Finset ℕ) (g : Finset Face) : Set ℕ :=
  {s | ∃ e ⊆ g, planar v e ∧ (g \ e).card=s}

/-- Skewness attains its greatest value at the last nonzero column. -/
theorem main : ∀ n : ℕ, 3<n →
    IsGreatest {len : ℕ | ∃ g ⊆ (Finset.range n).powersetCard 2,
      ∃ k, IsLeast (deletionCounts (Finset.range n) g) k ∧ len=k+1}
      (1+(n-4)*((n-4)+1)/2) := by
  sorry

end OMA.S_oeis_a294224
