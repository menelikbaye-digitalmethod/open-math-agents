import Mathlib

/-!
# Functoriality of the Laplacian lattice of a multigraph

Source: https://mathoverflow.net/questions/303272

The question asks for a category of finite connected undirected loopless
multigraphs, with graph homomorphisms as its morphisms, on which the
Laplacian lattice is functorial with values in abelian groups. The source
allows a contravariant functor.

Formalization notes:
* A multigraph is a symmetric matrix of natural edge multiplicities on a
  finite labelled vertex set. A zero diagonal excludes loops. Its support
  must be connected.
* As in the source, adjacency entries are zero or one, and the degree
  counts incident edges with multiplicity. The range of the integer
  linear map given by the Laplacian matrix is its column lattice.
* The chosen graph homomorphisms are locally bijective on sets of distinct
  neighbors and preserve degrees. Local bijectivity ensures adjacency
  preservation. Degree preservation accommodates the two conventions for
  adjacency and degree used together in the question.
* The functor sends a graph to its column lattice up to additive equivalence.
  Its action on lattice vectors is precomposition with the vertex map under
  these equivalences. A disproof would rule out this construction.
-/

namespace OMA.S_mo_303272

open CategoryTheory
open scoped BigOperators

def supportGraph {n : ℕ} (m : Fin n → Fin n → ℕ)
    (hs : ∀ v w, m v w = m w v) (hd : ∀ v, m v v = 0) :
    SimpleGraph (Fin n) where
  Adj v w := 0 < m v w
  symm := ⟨by
    intro v w h
    simpa only [← hs v w] using h⟩
  loopless := ⟨by
    intro v h
    simpa only [hd v, lt_self_iff_false] using h⟩

structure Multigraph where
  n : ℕ
  multiplicity : Fin n → Fin n → ℕ
  symmetric : ∀ v w, multiplicity v w = multiplicity w v
  loopless : ∀ v, multiplicity v v = 0
  connected : (supportGraph multiplicity symmetric loopless).Connected

def valence (G : Multigraph) (v : Fin G.n) : ℤ :=
  ∑ w, (G.multiplicity v w : ℤ)

def neighbors (G : Multigraph) (v : Fin G.n) : Set (Fin G.n) :=
  {w | 0 < G.multiplicity v w}

def adjacency (G : Multigraph) : Matrix (Fin G.n) (Fin G.n) ℤ :=
  Matrix.of fun v w => if 0 < G.multiplicity v w then 1 else 0

def laplacian (G : Multigraph) : Matrix (Fin G.n) (Fin G.n) ℤ :=
  Matrix.diagonal (valence G) - adjacency G

def lattice (G : Multigraph) : Submodule ℤ (Fin G.n → ℤ) :=
  LinearMap.range (laplacian G).mulVecLin

abbrev Cover (G H : Multigraph) :=
  {f : Fin G.n → Fin H.n // ∀ v,
    valence G v = valence H (f v) ∧ Set.BijOn f (neighbors G v) (neighbors H (f v))}

instance : SmallCategory Multigraph where
  Hom := Cover
  id G := ⟨id, fun v => ⟨rfl, Set.bijOn_id (neighbors G v)⟩⟩
  comp f g := ⟨g.1 ∘ f.1, fun v =>
    ⟨(f.2 v).1.trans (g.2 (f.1 v)).1, (g.2 (f.1 v)).2.comp (f.2 v).2⟩⟩
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

theorem main :
    ∃ (F : Multigraphᵒᵖ ⥤ AddCommGrpCat)
      (e : ∀ G : Multigraph, F.obj (Opposite.op G) ≃+ lattice G),
      ∀ (G H : Multigraph) (f : G ⟶ H) (x : lattice H),
        (e G (F.map f.op ((e H).symm x))).val = x.val ∘ (f : Cover G H).val := by
  sorry

end OMA.S_mo_303272
