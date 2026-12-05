import Mathlib

open Matrix MvPolynomial

namespace OMA.S_mo_365567

abbrev PolyMatrix (K : Type*) [Field K] (n m : ℕ) :=
  Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) K)

noncomputable def pencil {K : Type*} [Field K] {n m : ℕ}
    (A : Fin n → Matrix (Fin m) (Fin m) K) : PolyMatrix K n m :=
  fun i j => ∑ k, X k * C (A k i j)

noncomputable def minorIdeal {K : Type*} [Field K] {n m : ℕ} (r : ℕ) (M : PolyMatrix K n m) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range fun p : (Fin r ↪ Fin m) × (Fin r ↪ Fin m) =>
    (M.submatrix p.1 p.2).det)

-- Source https://mathoverflow.net/questions/365567.
-- A nonzero outer product over a field has rank one, and every rank-one matrix
-- is such a product. All row and column embeddings generate the minor ideal.
theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (n m r : ℕ), 1 ≤ r → r ≤ m →
      ∀ A : Fin n → Matrix (Fin m) (Fin m) K,
        LinearIndependent K A →
        (∀ i, ∃ u v : Fin m → K, u ≠ 0 ∧ v ≠ 0 ∧ A i = vecMulVec u v) →
        (minorIdeal r (pencil A)).radical = minorIdeal r (pencil A) := by sorry

end OMA.S_mo_365567
