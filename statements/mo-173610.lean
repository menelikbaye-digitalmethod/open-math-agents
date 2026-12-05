import Mathlib
/-! # Representations of orthogonal groups vs representations of reflection groups
https://mathoverflow.net/questions/173610

A generator-matrix classification test. Take any generating family of the finite
reflection subgroup, for example the given generating reflections. Solve the
homogeneous linear system Aρ(s) = ρ(s)A for the generator matrices. Keep exactly
those representations for which the determinant polynomial on this solution
space has no nonzero zero over the chosen field. The test works over both the
real and complex numbers and does not require a list of the irreducibles of G.
We use basis-independent matrices (linear endomorphisms) for the test.
-/
namespace OMA.S_mo_173610
 theorem main : ∀ {K V W : Type*} [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [Nontrivial W] (G : Subgroup (V ≃ₗᵢ[K] V)) [Fintype G] (S : Finset G),
    Subgroup.closure (↑S : Set G) = ⊤ →
    ∀ (ρ : Representation K (V ≃ₗᵢ[K] V) W),
    (∀ U : Submodule K W, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) →
    ((∀ U : Submodule K W, (∀ (g : G) x, x ∈ U → ρ g.val x ∈ U) → U = ⊥ ∨ U = ⊤) ↔
      ∀ A : W →ₗ[K] W, (∀ s ∈ S, Commute A (ρ s.val)) → A ≠ 0 → LinearMap.det A ≠ 0) := by sorry
end OMA.S_mo_173610
