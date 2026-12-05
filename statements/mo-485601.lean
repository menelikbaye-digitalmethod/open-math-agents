import Mathlib
/-! # Laplacian and cochain homotopies
Source: https://mathoverflow.net/questions/485601

The finite-dimensional Hodge-theoretic relationship: for a square-zero
differential on an inner product complex, its adjoint is a null homotopy
for the Laplacian. The Laplacian kills cohomology, but its kernel supplies
unique representatives for every cohomology class. We use the total-space
model of a complex (the assertions do not require the grading).
-/
namespace OMA.S_mo_485601
 theorem main : ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (d : V →ₗ[ℝ] V), d.comp d = 0 →
    let δ := d.adjoint
    let L := d.comp δ + δ.comp d
    d.comp L = L.comp d ∧
    (∀ z, d z = 0 → L z = d (δ z)) ∧
    (∀ z, d z = 0 → ∃! h, L h = 0 ∧ ∃ y, z = h + d y) := by sorry
end OMA.S_mo_485601
