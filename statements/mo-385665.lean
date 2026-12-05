import Mathlib

/-!
# Formulas to determine the value of graph energy with addition or deletion of edges

Source: https://mathoverflow.net/questions/385665
Credit: @zarnab222-dev

The energy of a graph is the sum of the absolute values of the eigenvalues of its adjacency
matrix. Starting from G = K_4 and deleting one edge at a time, the asker observes
E(G) = 6, E(G_1) = 1 + sqrt 17, E(G_2) = 4, E(G_3) = 2 sqrt 5, E(G_4) = 2 sqrt 2, E(G_5) = 2.
This states these six values for the chain on the vertex set {0, 1, 2, 3} obtained by deleting,
in order, the edges 01, 23, 02, 12, 13 (so G_2 is the 4-cycle, G_3 the path with 4 vertices,
G_4 a path with 3 vertices plus an isolated vertex, G_5 a single edge plus two isolated
vertices; the source names the graphs only by the number of deleted edges, and this is the
chain realising its values). The eigenvalues are the roots, with multiplicity, of the
characteristic polynomial of the real adjacency matrix.
-/

namespace OMA.S_mo_385665

/-- Graph energy: the sum of the absolute values of the eigenvalues (roots of the
characteristic polynomial, with multiplicity). -/
noncomputable def energy (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (A.charpoly.roots.map (fun x => |x|)).sum

/-- K_4. -/
def G0 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0]
/-- K_4 minus the edge 01. -/
def G1 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0]
/-- Then minus the edge 23. -/
def G2 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 1, 1; 0, 0, 1, 1; 1, 1, 0, 0; 1, 1, 0, 0]
/-- Then minus the edge 02. -/
def G3 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; 0, 0, 1, 1; 0, 1, 0, 0; 1, 1, 0, 0]
/-- Then minus the edge 12. -/
def G4 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; 0, 0, 0, 1; 0, 0, 0, 0; 1, 1, 0, 0]
/-- Then minus the edge 13. -/
def G5 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]

theorem main : energy G0 = 6 ∧ energy G1 = 1 + Real.sqrt 17 ∧ energy G2 = 4 ∧
    energy G3 = 2 * Real.sqrt 5 ∧ energy G4 = 2 * Real.sqrt 2 ∧ energy G5 = 2 := by
  sorry

end OMA.S_mo_385665
