import Mathlib

namespace OMA.S_mo_416877

/-- The indexing of the compound matrix retains the chosen rows and columns. -/
def compound {K : Type} [Field K] {n : ℕ} (p : ℕ)
    (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin p ↪o Fin n) (Fin p ↪o Fin n) K :=
  fun rows cols => (A.submatrix rows cols).det

noncomputable def compoundDet {K : Type} [Field K] {n : ℕ} (p : ℕ)
    (A : Matrix (Fin n) (Fin n) K) : K := by
  classical
  exact (compound p A).det

/-- Powers of the eigenvalues over the algebraic closure. -/
def poweredEigenvalues {K : Type} [Field K] {n : ℕ}
    (p : ℕ) (A : Matrix (Fin n) (Fin n) K) : Set (AlgebraicClosure K) :=
  (fun x : AlgebraicClosure K => x ^ p) ''
    {x | A.charpoly.eval₂ (algebraMap K (AlgebraicClosure K)) x = 0}

/-- For the allowed range including the top compound, an invertible indexed
compound matrix does not always determine the powers of the eigenvalues. -/
theorem main :
    ¬ (∀ (K : Type) [Field K] (n p : ℕ), 0 < p → p ≤ n →
      ∀ (A B : Matrix (Fin n) (Fin n) K),
        compoundDet p A ≠ 0 → compound p A = compound p B →
        poweredEigenvalues p A = poweredEigenvalues p B) := by
  sorry

end OMA.S_mo_416877
