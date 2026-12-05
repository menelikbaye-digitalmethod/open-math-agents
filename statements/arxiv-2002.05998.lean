import Mathlib

/-!
# Monotonic versus general k-bend EPG graphs for k = 4 and k = 6

Source: https://arxiv.org/abs/2002.05998
Credit: Sudharsan Rajendiran

A graph is EPG if each vertex can be assigned a path on the grid so that two distinct vertices
are adjacent iff their paths share a grid edge. `B_k` is the class of graphs with an EPG
representation in which every path has at most `k` bends; `B_k^m` is the class of graphs with
such a representation in which every path is additionally ascending in both columns and rows.
Trivially `B_k^m ⊆ B_k`; the paper proves the inclusion is proper for k ∈ {1,2,3,5} and k ≥ 7,
and conjectures that `B_k^m ⊊ B_k` also holds for k ∈ {4, 6}.

Conventions: grid points are `ℤ × ℤ`; a grid path is a list of at least two pairwise distinct
grid points with consecutive points at unit distance; a bend is an index where two consecutive
unit steps differ; ascending in both columns and rows means every step is `(1,0)` or `(0,1)`.
Graphs are finite simple graphs on `Fin n`. Paths of distinct vertices may coincide.
The conjecture is stated as: for k ∈ {4, 6} some finite graph lies in `B_k` but not in `B_k^m`.
-/

namespace OMA.S_arxiv_2002_05998

/-- Grid points. -/
abbrev Pt := ℤ × ℤ

/-- The list of unit steps of a path (differences of consecutive points). -/
def steps (P : List Pt) : List Pt := (P.zip P.tail).map (fun q => q.2 - q.1)

/-- A grid path: at least two pairwise distinct points, consecutive points at unit distance. -/
def IsGridPath (P : List Pt) : Prop :=
  2 ≤ P.length ∧ P.Nodup ∧ ∀ d ∈ steps P, |d.1| + |d.2| = 1

/-- Number of bends: positions where two consecutive steps have different directions. -/
def bends (P : List Pt) : ℕ :=
  ((steps P).zip (steps P).tail).countP (fun q => q.1 != q.2)

/-- Ascending in both columns and rows: every step goes right or up. -/
def IsAscending (P : List Pt) : Prop :=
  ∀ d ∈ steps P, d = (1, 0) ∨ d = (0, 1)

/-- The grid edges used by a path, as unordered pairs of consecutive points. -/
def gridEdges (P : List Pt) : List (Sym2 Pt) :=
  (P.zip P.tail).map (fun q => s(q.1, q.2))

/-- `f` is an EPG representation of `G`: distinct vertices are adjacent iff their paths share
a grid edge. -/
def IsEPGRep {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → List Pt) : Prop :=
  (∀ v, IsGridPath (f v)) ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ ∃ e ∈ gridEdges (f u), e ∈ gridEdges (f v))

/-- Membership in `B_k`: a `k`-bend EPG representation exists. -/
def InB {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → List Pt, IsEPGRep G f ∧ ∀ v, bends (f v) ≤ k

/-- Membership in `B_k^m`: a monotonic (ascending) `k`-bend EPG representation exists. -/
def InBm {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → List Pt, IsEPGRep G f ∧ ∀ v, bends (f v) ≤ k ∧ IsAscending (f v)

theorem main :
    ∀ k ∈ ({4, 6} : Finset ℕ), ∃ (n : ℕ) (G : SimpleGraph (Fin n)), InB k G ∧ ¬ InBm k G := by
  sorry

end OMA.S_arxiv_2002_05998
