import Mathlib

/-!
# Spectral transfer for the Kasteleyn–Percus matrix of a split path network
Source: https://mathoverflow.net/questions/156323
Credit: @ihor-sokoliuk

Order the n sources and sinks, followed by the r transit vertices, and normalize
each artificial pivot to +1. The four blocks give the edge weights from sources
or transit vertices to sinks or transit vertices. A directed acyclic network has
nilpotent internal adjacency A. In the transfer matrix each internally visited
vertex contributes a factor z, so z=1 gives the ordinary path matrix.
-/

namespace OMA.S_mo_156323

noncomputable def splitMatrix {n r : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin r) ℂ) (C : Matrix (Fin r) (Fin n) ℂ)
    (A : Matrix (Fin r) (Fin r) ℂ) :=
  Matrix.fromBlocks D B (-C) (1 - A)

noncomputable def pathMatrix {n r : ℕ} (D : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin r) ℂ) (C : Matrix (Fin r) (Fin n) ℂ)
    (A : Matrix (Fin r) (Fin r) ℂ) (z : ℂ) :=
  D + B * (z • ∑ j ∈ Finset.range r, (z • A) ^ j) * C

theorem main :
    ∀ (n r : ℕ) (D : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin r) ℂ)
      (C : Matrix (Fin r) (Fin n) ℂ) (A : Matrix (Fin r) (Fin r) ℂ), A ^ r = 0 →
      ∀ x : ℂ, x ≠ 1 →
        (splitMatrix D B C A).charpoly.eval x =
          (x - 1) ^ r * (pathMatrix D B C A (1 - x)⁻¹).charpoly.eval x := by
  sorry

end OMA.S_mo_156323
