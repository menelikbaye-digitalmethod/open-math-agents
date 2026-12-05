import Mathlib

open Matrix
open scoped MatrixOrder

namespace OMA.S_mo_476602

noncomputable def frobeniusNorm {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  letI : NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup
  ‖A‖

def frobeniusInner {m n : Type} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ℝ :=
  (A * Bᵀ).trace

/--
For real rectangular matrices let Q(A) = √(AAᵀ), the positive semidefinite
square root. For even integers p ≥ 4, the question asks for a positive C depending
only on the dimensions, such that |A − B|^p ≤ C^p ⟨Q(B)^(p−2) B − Q(A)^(p−2) A, B − A⟩
for every A and B. The norm and inner product are Frobenius for the rectangular matrices.
Source: https://mathoverflow.net/questions/476602
-/
theorem main :
    ∀ d c : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ), 4 ≤ p → Even p →
      ∀ A B : Matrix (Fin d) (Fin c) ℝ,
        frobeniusNorm (A - B) ^ p ≤ C ^ p *
          frobeniusInner
            (CFC.sqrt (B * Bᵀ) ^ (p - 2) * B - CFC.sqrt (A * Aᵀ) ^ (p - 2) * A)
            (B - A) := by
  sorry

end OMA.S_mo_476602
