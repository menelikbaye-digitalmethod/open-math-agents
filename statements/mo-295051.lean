import Mathlib

/-! # Multiplicative structure on Deligne cohomology
Source: https://mathoverflow.net/questions/295051

Take the smooth projective complex point. In weights 1 and 2 its Deligne
complexes are `[ℤ → ℂ]` in degrees 0 and 1 with the period maps below.
The terms are flat over ℤ. In degree 2 of the tensor complex every element
is a cocycle, whereas the target has zero in degree 2 (there are no 1-forms).
-/
namespace OMA.S_mo_295051

noncomputable def lattice (p : ℕ) : ℤ →ₗ[ℤ] ℂ :=
  (Algebra.linearMap ℤ ℂ).smulRight ((2 * (Real.pi : ℂ) * Complex.I) ^ p)

noncomputable def tensorDifferential :
    ((TensorProduct ℤ ℤ ℂ) × (TensorProduct ℤ ℂ ℤ)) →ₗ[ℤ] TensorProduct ℤ ℂ ℂ :=
  (TensorProduct.map (lattice 1) (LinearMap.id : ℂ →ₗ[ℤ] ℂ)).coprod
    (-TensorProduct.map (LinearMap.id : ℂ →ₗ[ℤ] ℂ) (lattice 1))

/-- Failure of injectivity on H² for the Deligne cup map on the point:
`1 ⊗ 1` necessarily maps to zero, yet is not a coboundary. -/
theorem main : (1 : ℂ) ⊗ₜ[ℤ] (1 : ℂ) ∉ LinearMap.range tensorDifferential := by sorry

end OMA.S_mo_295051
