import Mathlib

/-!
# Polynomial factorization of counts of fixed-genus even-valent maps

Source: https://arxiv.org/abs/2505.01633 (Remark 3.9, second bullet)

For fixed genus g and positive number j of vertices, the count of
connected labeled maps with valence 2ν is conjectured to be the j-th
power of the Catalan number Cν times a polynomial in ν of degree
3(g+j-1). The cyclic order of the labeled half-edges is fixed at each vertex.
-/

namespace OMA.S_arxiv_2505_01633

abbrev HalfEdge (v j : ℕ) := Fin j × Fin (2 * v)

/-- Follow a paired half-edge, then advance cyclically around its vertex. -/
def faceStep {v j : ℕ} (pair : Equiv.Perm (HalfEdge v j)) (e : HalfEdge v j) :
    HalfEdge v j :=
  let (i, k) := pair e
  (i, ⟨(k.val + 1) % (2 * v), Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩)

/-- A code putting the half-edges in vertex order, then in local order. -/
def code {v j : ℕ} (e : HalfEdge v j) : ℕ :=
  e.1.val * (2 * v) + e.2.val

/-- Count a face by its least half-edge around the associated orbit. -/
noncomputable def faces {v j : ℕ} (pair : Equiv.Perm (HalfEdge v j)) : ℕ :=
  Set.ncard {e : HalfEdge v j | ∀ k : ℕ, code e ≤ code ((faceStep pair)^[k] e)}

def vertexLink {v j : ℕ} (pair : Equiv.Perm (HalfEdge v j)) (x y : Fin j) : Prop :=
  ∃ k : Fin (2 * v), (pair (x, k)).1 = y

/-- The number of connected pairings with genus g from the Euler formula
vertices - edges + faces = 2 - 2g. -/
noncomputable def mapCount (g v j : ℕ) : ℕ :=
  Set.ncard {pair : Equiv.Perm (HalfEdge v j) |
    Function.Involutive pair ∧ (∀ e, pair e ≠ e) ∧
      (∀ x y, Relation.EqvGen (vertexLink pair) x y) ∧
      j + faces pair + 2 * g = v * j + 2}

theorem main : ∀ g j : ℕ, 0 < j →
    ∃ S : Polynomial ℚ, S.natDegree = 3 * (g + j - 1) ∧
      ∀ v : ℕ, 0 < v →
        (mapCount g v j : ℚ) = (catalan v : ℚ) ^ j * S.eval (v : ℚ) := by
  sorry

end OMA.S_arxiv_2505_01633
