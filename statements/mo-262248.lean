import Mathlib

/-!
# Special unitary group of an affine algebra is integral

Source: https://mathoverflow.net/questions/262248

The claim is false: take the affine algebra `ℂ` with the identity involution
and the hermitian form with Gram matrix `diag(1,0)` on `ℂ²`. The
isometry functor of determinant one is already an affine scheme in this
case. Its coordinate algebra is the quotient by `det U - 1` and all
entries of `Uᵀ J U - J`, where `U` is the universal two-by-two matrix.
-/

namespace OMA.S_mo_262248

noncomputable section

abbrev P := MvPolynomial (Fin 2 × Fin 2) ℂ

def U : Matrix (Fin 2) (Fin 2) P := fun i j => MvPolynomial.X (i, j)

def J : Matrix (Fin 2) (Fin 2) P := !![1, 0; 0, 0]

def relations : Set P :=
  insert (U.det - 1) (Set.range fun ij : Fin 2 × Fin 2 =>
    (U.transpose * J * U - J) ij.1 ij.2)

abbrev coordinateRing := P ⧸ Ideal.span relations

/-- The special unitary scheme for this allowed hermitian form is not integral. -/
theorem main : ¬ IsDomain coordinateRing := by
  sorry

end
end OMA.S_mo_262248
