import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Closed-walk spectra of equal-part complete multipartite graphs

Answer to MathOverflow 371118. The vertices are pairs consisting of a part
label and a position within that part. Distinct part labels are adjacent.
The trace of the kth adjacency power counts the closed walks of length k.

Source: https://mathoverflow.net/questions/371118
-/

open Matrix Polynomial

namespace OMA.S_mo_371118

/-- Complete multipartite graph with r equal parts each of size s. -/
def multipartite (r s : ℕ) : SimpleGraph (Fin r × Fin s) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (r s : ℕ) : DecidableRel (multipartite r s).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 ≠ v.1))

/-- The rational adjacency matrix of the complete multipartite graph. -/
noncomputable def A (r s : ℕ) : Matrix (Fin r × Fin s) (Fin r × Fin s) ℚ :=
  (multipartite r s).adjMatrix ℚ

theorem main : ∀ (r s : ℕ), 3 ≤ r → 2 ≤ s →
    (A r s).charpoly =
      X ^ (r * s - r) * (X + C (s : ℚ)) ^ (r - 1) *
        (X - C ((s : ℚ) * ((r : ℚ) - 1))) ∧
    ∀ k : ℕ, 0 < k → (A r s ^ k).trace =
      ((s : ℚ) * ((r : ℚ) - 1)) ^ k + ((r : ℚ) - 1) * (-(s : ℚ)) ^ k := by
  sorry

end OMA.S_mo_371118
