import Mathlib

/-!
# Orthogonality of eigenpolynomials with distinct eigenvalues

Teije Kuijper, *Jacobi polynomials on the simplex of Hermitian matrices and zonal
spherical functions on partial flag manifolds*, Section 1.3, the orthogonality
identity preceding Definition 1.5.
https://arxiv.org/abs/2607.25760

The proof works for any complex subspace of functions on the measure space,
so the space of invariant polynomials is represented by its underlying function
subspace. Symmetry uses the bilinear pairing given by integration of the product.
-/

namespace OMA.S_arxiv_2607_25760

open MeasureTheory

theorem main : ∀ {V : Type*} [MeasurableSpace V] (μ : Measure V)
    (W : Submodule ℂ (V → ℂ)) (L : W →ₗ[ℂ] W),
    (∀ f g : W, (∫ x, (L f).1 x * g.1 x ∂μ) = ∫ x, f.1 x * (L g).1 x ∂μ) →
    ∀ (f g : W) (lam nu : ℂ), lam ≠ nu → L f = lam • f → L g = nu • g →
    (∫ x, f.1 x * g.1 x ∂μ) = 0 := by
  sorry

end OMA.S_arxiv_2607_25760
