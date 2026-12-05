import Mathlib

namespace OMA.S_mo_420098

/-!
MathOverflow 420098: Minimal number of generators of kernel of a matrix of polynomials over Q and Z.

Let R' = Q[x_1, ..., x_n] and let M' be a submodule of R'^k. Choose a generating set of M' of
least cardinality l consisting of polynomials with integer coefficients, and let A be the k x l
matrix whose columns are these generators. Let phi' : R'^l -> R'^k and phi : R^l -> R^k (where
R = Z[x_1, ..., x_n]) be the linear maps associated with A. Is the minimal number of generators of
ker phi as an R-module equal to the minimal number of generators of ker phi' as an R'-module?
-/

theorem main :
    ∀ (n k l : ℕ) (A : Matrix (Fin k) (Fin l) (MvPolynomial (Fin n) ℤ)),
      let R := MvPolynomial (Fin n) ℤ
      let R' := MvPolynomial (Fin n) ℚ
      let A' : Matrix (Fin k) (Fin l) R' := A.map (MvPolynomial.map (Int.castRingHom ℚ))
      let φ : (Fin l → R) →ₗ[R] (Fin k → R) := Matrix.mulVecLin A
      let φ' : (Fin l → R') →ₗ[R'] (Fin k → R') := Matrix.mulVecLin A'
      (∀ (m : ℕ) (g : Fin m → ↥(LinearMap.range φ')),
        Submodule.span R' (Set.range g) = ⊤ → l ≤ m) →
      sInf { m : ℕ | ∃ g : Fin m → ↥(LinearMap.ker φ), Submodule.span R (Set.range g) = ⊤ } =
        sInf { m : ℕ | ∃ g : Fin m → ↥(LinearMap.ker φ'),
          Submodule.span R' (Set.range g) = ⊤ } := by
  sorry

end OMA.S_mo_420098
