import Mathlib

/-!
# Spin equivariance of the flat Dirac operator

Source: https://mathoverflow.net/questions/285676

The question asks why equivariance of the Clifford symbol implies
equivariance of the constant-coefficient Dirac operator on flat space.

## Formalization notes

The source uses the Clifford convention in which unit vectors square to
the identity, so the quadratic form is the Euclidean inner product on
the diagonal. The spinor dimension is 2^(n/2), with natural number
division, and the Clifford action is a real algebra map to complex-linear
endomorphisms of spinors.

A spin element acts on the base by the orthogonal map q specified by
Clifford conjugation. The hypothesis states this relation after
multiplication on the right by the spin element. On a spinor field, the
action applies the spinor representation to the field value at q⁻¹ x.
The partial derivatives in the Dirac operator are the Fréchet derivative
evaluated on the standard orthonormal basis.
-/

namespace OMA.S_mo_285676

abbrev Base (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Spinors (n : ℕ) := EuclideanSpace ℂ (Fin (2 ^ (n / 2)))

noncomputable def euclideanQuadratic (n : ℕ) : QuadraticForm ℝ (Base n) :=
  LinearMap.BilinMap.toQuadraticMap (innerₗ (Base n))

abbrev Representation (n : ℕ) :=
  CliffordAlgebra (euclideanQuadratic n) →ₐ[ℝ] Module.End ℂ (Spinors n)

/-- Apply the flat Dirac operator in the standard orthonormal basis. -/
noncomputable def dirac {n : ℕ} (ρ : Representation n) (f : Base n → Spinors n)
    (x : Base n) : Spinors n :=
  ∑ j : Fin n, let e := EuclideanSpace.basisFun (Fin n) ℝ j
    ρ (CliffordAlgebra.ι (euclideanQuadratic n) e) (fderiv ℝ f x e)

theorem main : ∀ (n : ℕ) (ρ : Representation n)
    (g : spinGroup (euclideanQuadratic n)) (q : Base n ≃ₗᵢ[ℝ] Base n),
    (∀ v : Base n, CliffordAlgebra.ι (euclideanQuadratic n) (q v) * (g : CliffordAlgebra _) =
      (g : CliffordAlgebra _) * CliffordAlgebra.ι (euclideanQuadratic n) v) →
    ∀ (f : Base n → Spinors n), ContDiff ℝ ⊤ f → ∀ x : Base n,
      dirac ρ (fun y => ρ (g : CliffordAlgebra _) (f (q.symm y))) x =
        ρ (g : CliffordAlgebra _) (dirac ρ f (q.symm x)) := by
  sorry

end OMA.S_mo_285676
