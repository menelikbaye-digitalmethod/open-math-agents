import Mathlib

/-!
# Nonisomorphic simply connected complexes with the same Hodge spectra

Source: https://mathoverflow.net/questions/498158
Credit: @romechenko

Take the join of an edge on vertices 6 and 7 with each of the two graphs
on vertices 0 through 5 listed below. These are contractible pure
three-dimensional complexes, and their tetrahedra are connected by
shared triangles. The equality is degree by degree, so it also implies
equality of the spectrum of the full direct sum.
-/

namespace OMA.S_mo_498158

abbrev Vertex := Fin 8
abbrev Complex := Finset Vertex → Prop

def edgesA : Finset (Finset Vertex) :=
  {{0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 4}, {1, 5}, {2, 3}}

def edgesB : Finset (Finset Vertex) :=
  {{0, 2}, {0, 4}, {0, 5}, {1, 2}, {1, 4}, {1, 5}, {2, 3}}

def joinEdge (edges : Finset (Finset Vertex)) : Complex := fun s =>
  ∃ e ∈ edges, s ⊆ (insert 6 (insert 7 e))

def PureThree (X : Complex) : Prop :=
  (∃ s, X s ∧ s.card = 4) ∧ ∀ s, X s → ∃ t, X t ∧ t.card = 4 ∧ s ⊆ t

def FaceConnected (X : Complex) : Prop :=
  ∀ s t, X s → s.card = 4 → X t → t.card = 4 →
    Relation.ReflTransGen (fun a b : Finset Vertex =>
      X a ∧ a.card = 4 ∧ X b ∧ b.card = 4 ∧ (a ∩ b).card = 3) s t

noncomputable def realization (X : Complex) : Set (Vertex → ℝ) := by
  classical
  exact {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧ X (Finset.univ.filter (fun v => x v ≠ 0))}

abbrev Face (X : Complex) (k : ℕ) := {s : Finset Vertex // X s ∧ s.card = k + 1}

noncomputable local instance (X : Complex) (k : ℕ) : Fintype (Face X k) :=
  Fintype.ofFinite (Face X k)

noncomputable local instance (X : Complex) (k : ℕ) : DecidableEq (Face X k) :=
  Classical.decEq _

def boundary (X : Complex) (k : ℕ) : Matrix (Face X k) (Face X (k + 1)) ℤ :=
  fun s t => ∑ v ∈ t.val, if t.val.erase v = s.val then
    (-1 : ℤ) ^ (t.val.filter (fun w => w < v)).card else 0

noncomputable def laplacian (X : Complex) : (k : ℕ) → Matrix (Face X k) (Face X k) ℤ
  | 0 => boundary X 0 * (boundary X 0).transpose
  | k + 1 => (boundary X k).transpose * boundary X k +
      boundary X (k + 1) * (boundary X (k + 1)).transpose

def Isomorphic (X Y : Complex) : Prop :=
  ∃ e : Equiv.Perm Vertex, ∀ s, X s ↔ Y (s.map e.toEmbedding)

theorem main :
    let A := joinEdge edgesA
    let B := joinEdge edgesB
    (PureThree A ∧ FaceConnected A ∧ SimplyConnectedSpace ↥(realization A)) ∧
    (PureThree B ∧ FaceConnected B ∧ SimplyConnectedSpace ↥(realization B)) ∧
    ¬ Isomorphic A B ∧
    ∀ k : ℕ, (laplacian A k).charpoly = (laplacian B k).charpoly := by
  sorry

end OMA.S_mo_498158
