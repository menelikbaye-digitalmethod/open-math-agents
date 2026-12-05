import Mathlib

/-!
# The spectrum of a graph does not determine the spectra of its two star constructions

Source: https://mathoverflow.net/questions/147416

From a graph G the question builds G′ (a star at every vertex, with all copies of the same vertex
joined into a clique) and G″ (the same stars, with two vertices in different stars joined when
their labels are adjacent in G), and asks what can be said about the adjacency spectra of G′ and
G″ given the spectrum of G. `main` shows that the spectrum of G determines neither: two connected
cospectral graphs on six vertices have non-cospectral G′ and non-cospectral G″. Vertices of the
constructions are pairs (center, label) with the label equal to the center or adjacent to it;
the remaining pairs are isolated padding, equally many for both graphs.
-/

namespace OMA.S_mo_147416

abbrev V := Fin 6
abbrev Edges := List (V × V)

def first : Edges := [(0,1), (0,2), (0,3), (0,4), (0,5), (1,4), (2,3)]
def second : Edges := [(0,2), (0,3), (0,5), (1,2), (1,3), (1,4), (2,3)]

def edge (es : Edges) (a b : V) : Bool :=
  a != b && ((a,b) ∈ es || (b,a) ∈ es)

def graph (es : Edges) : SimpleGraph V where
  Adj a b := edge es a b = true
  symm := ⟨fun a b h => by simpa [edge, ne_comm, or_comm] using h⟩
  loopless := ⟨fun a => by simp [edge]⟩

def original (es : Edges) : Matrix V V ℤ :=
  Matrix.of fun a b => if edge es a b then 1 else 0

def valid (es : Edges) (v : V × V) : Bool :=
  v.1 == v.2 || edge es v.1 v.2

def vertices (es : Edges) : Finset (V × V) :=
  Finset.univ.filter fun x => valid es x

/-- G′: star edges (center to its labels) and cliques on equal labels. -/
def firstConstruction (es : Edges) : Matrix (V × V) (V × V) ℤ :=
  Matrix.of fun a b => if valid es a && valid es b && a != b &&
    (a.2 == b.2 || (a.1 == b.1 && (a.1 == a.2 || b.1 == b.2))) then 1 else 0

/-- G″: star edges, and vertices of different stars joined when their labels are adjacent. -/
def secondConstruction (es : Edges) : Matrix (V × V) (V × V) ℤ :=
  Matrix.of fun a b => if valid es a && valid es b && a != b &&
    ((a.1 != b.1 && edge es a.2 b.2) || (a.1 == b.1 && (a.1 == a.2 || b.1 == b.2))) then 1 else 0

theorem main :
    (graph first).Connected ∧ (graph second).Connected ∧
    (vertices first).card = (vertices second).card ∧
    (original first).charpoly = (original second).charpoly ∧
    (firstConstruction first).charpoly ≠ (firstConstruction second).charpoly ∧
    (secondConstruction first).charpoly ≠ (secondConstruction second).charpoly := by
  sorry

end OMA.S_mo_147416
