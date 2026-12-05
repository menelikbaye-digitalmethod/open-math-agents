import Mathlib
/-! # Finding a subspace with desired angles between vectors
https://mathoverflow.net/questions/264136

Parameterize a k-plane by its basis matrix. `imageVec` is the orthogonal
projection multiplied by det(AᵀA), a common factor irrelevant to cosines.
Enumerate rational basis matrices, discard inadmissible ones and keep the
smallest loss. The finite-prefix guarantee compares against any real basis.
-/
namespace OMA.S_mo_264136
open Matrix
abbrev Mat (n k : ℕ) := Matrix (Fin n) (Fin k) ℝ
noncomputable def gram {n k} (A : Mat n k) := A.transpose * A
noncomputable def imageVec {n k} (A : Mat n k) (x : Fin n → ℝ) := (A * (gram A).adjugate * A.transpose).mulVec x
noncomputable def dot {n} (x y : Fin n → ℝ) := ∑ t, x t * y t
noncomputable def valid {n k m} (v : Fin m → Fin n → ℝ) (A : Mat n k) : Prop := (gram A).det ≠ 0 ∧ ∀ i, 0 < dot (imageVec A (v i)) (imageVec A (v i))
noncomputable def loss {n k m} (v : Fin m → Fin n → ℝ) (d : Fin m → Fin m → ℝ) (A : Mat n k) := ∑ i, ∑ j, (dot (imageVec A (v i)) (imageVec A (v j)) / (Real.sqrt (dot (imageVec A (v i)) (imageVec A (v i))) * Real.sqrt (dot (imageVec A (v j)) (imageVec A (v j)))) - d i j)^2
def castMat {n k} (Q : Matrix (Fin n) (Fin k) ℚ) : Mat n k := fun i j => Q i j
theorem main : ∀ (n k m : ℕ) (v : Fin m → Fin n → ℝ) (d : Fin m → Fin m → ℝ) (enum : ℕ → Matrix (Fin n) (Fin k) ℚ), Function.Surjective enum → ∀ (A : Mat n k), valid v A → ∀ (ε : ℝ), 0 < ε → ∃ N, ∀ b ≥ N, ∃ t ≤ b, valid v (castMat (enum t)) ∧ loss v d (castMat (enum t)) < loss v d A + ε := by sorry
end OMA.S_mo_264136
