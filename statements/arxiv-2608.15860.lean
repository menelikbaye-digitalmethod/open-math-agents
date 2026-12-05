import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace OMA.S_arxiv_2608_15860

abbrev Vertex := Fin 6
abbrev Split := Fin 10
abbrev Triangle := Vertex × Vertex × Vertex

/-- The ten unordered partitions into two triangles, with the triangle containing 0 first.
Each triangle is oriented by its increasing cyclic order. -/
def triangles (s : Split) : Triangle × Triangle :=
  ![((0,1,2),(3,4,5)), ((0,1,3),(2,4,5)), ((0,1,4),(2,3,5)),
    ((0,1,5),(2,3,4)), ((0,2,3),(1,4,5)), ((0,2,4),(1,3,5)),
    ((0,2,5),(1,3,4)), ((0,3,4),(1,2,5)), ((0,3,5),(1,2,4)),
    ((0,4,5),(1,2,3))] s

def edgeSign (t : Triangle) (a b : Vertex) : ℤ :=
  let (i, j, k) := t
  if (a, b) = (i, j) ∨ (a, b) = (j, k) ∨ (a, b) = (k, i) then 1
  else if (b, a) = (i, j) ∨ (b, a) = (j, k) ∨ (b, a) = (k, i) then -1
  else 0

/-- The change vector for an ordered pair of disjoint oriented edges. -/
def edgeChange (a b c d : Vertex) (s : Split) : ℤ :=
  let (t, u) := triangles s
  edgeSign t a b * edgeSign u c d + edgeSign u a b * edgeSign t c d

def realizable : AddSubgroup (Split → ℤ) :=
  AddSubgroup.closure {v | ∃ a b c d : Vertex, [a, b, c, d].Nodup ∧ v = edgeChange a b c d}

/-- Lemma 6.5. Every even-total vector is an integer linear combination of edge changes. -/
theorem main : ∀ f : Split → ℤ,
    (∃ k : ℤ, (∑ s, f s) = k + k) → f ∈ realizable := by sorry

end OMA.S_arxiv_2608_15860
