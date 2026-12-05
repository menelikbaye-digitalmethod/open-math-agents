import Mathlib

/-!
# Compressing a real Laplacian using its nullspace

Source: https://mathoverflow.net/questions/465882

Given the real matrix L = AAᵀ + BᵀB and a basis of its n-dimensional
nullspace in dimension k, the question asks how to construct a matrix of
size k − n with the same nonzero eigenvalues, including repeated ones.

## Formalization notes

Regard L as an endomorphism of Euclidean space. An orthonormal basis of the
orthogonal complement of the supplied kernel gives the compression C by
taking inner products of its basis vectors with the images under L.
The characteristic-polynomial factor X^n removes exactly the zero
eigenvalues because C is nonsingular. The identity accounts for algebraic
multiplicities. The statement gives an exact matrix construction.
-/

open scoped InnerProductSpace

namespace OMA.S_mo_465882

theorem main : ∀ (k n a b : ℕ) (A : Matrix (Fin k) (Fin a) ℝ)
    (B : Matrix (Fin b) (Fin k) ℝ),
    let L := A * A.transpose + B.transpose * B
    let T := L.toEuclideanLin
    ∀ _kernelBasis : Module.Basis (Fin n) ℝ (LinearMap.ker T),
      ∃ U : OrthonormalBasis (Fin (k - n)) ℝ (LinearMap.ker T)ᗮ,
        let C : Matrix (Fin (k - n)) (Fin (k - n)) ℝ :=
          fun i j => ⟪(U i : EuclideanSpace ℝ (Fin k)), T (U j)⟫_ℝ
        C.det ≠ 0 ∧ L.charpoly = Polynomial.X ^ n * C.charpoly := by
  sorry

end OMA.S_mo_465882
