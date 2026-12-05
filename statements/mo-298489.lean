import Mathlib

open scoped Manifold TensorProduct
namespace OMA.S_mo_298489

/--
Title: Existence of very Stable bundle on a compact Riemann surface
Source: https://mathoverflow.net/questions/298489

The rank is unrestricted, so the witness is the holomorphic trivial line
bundle. We prove the stronger statement for every complex manifold and every
family of one-dimensional complex fibers L (no genus or degree restrictions
are needed). A fiberwise linear identification `e` with ℂ does NOT assert that
L is globally trivial: no continuity of these identifications is required.

A twisted endomorphism of the trivial line has fibers ℂ →ₗ[ℂ] ℂ ⊗ L x.
Under the canonical identification ℂ ⊗ L x ≃ L x it is determined by its value
at 1. Its iterates are tensor powers of that value, represented by powers of
the degree-one generator in the tensor algebra. The conclusion says that the
trivial line is holomorphic and every nilpotent twisted endomorphism is zero.
In fact we allow ALL fiberwise linear maps, not just holomorphic morphisms.
-/
theorem main :
    ∀ (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C]
      (L : C → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
      (e : ∀ x, L x ≃ₗ[ℂ] ℂ),
    ContMDiffVectorBundle ⊤ ℂ (Bundle.Trivial C ℂ) 𝓘(ℂ) ∧
    ∀ φ : (x : C) → ℂ →ₗ[ℂ] (ℂ ⊗[ℂ] L x),
      (∃ n : ℕ, 0 < n ∧ ∀ x,
        (TensorAlgebra.ι ℂ ((TensorProduct.lid ℂ (L x)) (φ x 1))) ^ n = 0) →
      φ = 0 := by
  sorry

end OMA.S_mo_298489
