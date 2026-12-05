import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OMA.S_arxiv_1802_08329

def minors {R : Type*} [CommRing R] {m n : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    Set R :=
  {x | ∃ (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n),
    (A.submatrix rows cols).det = x}

def fitting {R : Type*} [CommRing R] {m n : ℕ} (i : ℕ)
    (A : Matrix (Fin m) (Fin n) R) : Ideal R :=
  if m ≤ i ∨ n < m then ⊤ else Ideal.span (minors (m - i) A)

/-- Proposition 4.6(1), computed on a presentation matrix before and after reduction. -/
theorem main : ∀ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ}
    (i : ℕ) (A : Matrix (Fin m) (Fin n) R),
    fitting i (A.map (Ideal.Quotient.mk I)) =
      (fitting i A).map (Ideal.Quotient.mk I) := by
  sorry

end OMA.S_arxiv_1802_08329
